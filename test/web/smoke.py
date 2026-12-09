#!/usr/bin/env python3
"""Exercise the built frontend with Chromium and the real Pyodide worker."""

import os
import unittest
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from threading import Thread
from typing import Any
from urllib.parse import urlsplit

from playwright.sync_api import expect, sync_playwright

ROOT = Path(__file__).resolve().parents[2]
FIXTURES = ROOT / "test" / "resources" / "simple_example"
LAMBDA = "https://*.lambda-url.us-east-1.on.aws/**"
MERMAID = "https://cdn.jsdelivr.net/npm/mermaid@*/dist/mermaid.min.js"
BPMN_ASSETS = "https://cdn.jsdelivr.net/npm/bpmn-js@*/dist/**"
REPORT = "Mock Spin verification report"
PREVIEW_SCRIPT = """
window.mermaid = {
  initialize() {},
  async render(id) {
    const svg = `<svg xmlns="http://www.w3.org/2000/svg" id="${id}" viewBox="0 0 320 180"
      width="100%" style="max-width: 320px"><title>Test preview</title></svg>`;
    return { svg };
  },
};
"""
BPMN_VIEWER_SCRIPT = """
window.bpmnImports = [];
window.BpmnJS = class {
  constructor({ container }) {
    this.container = container;
  }
  get() {
    return { zoom() {}, stepZoom() {} };
  }
  async importXML(xml) {
    const document = new DOMParser().parseFromString(xml, 'application/xml');
    if (document.querySelector('parsererror')) throw new Error('Invalid XML');
    const diagrams = document.getElementsByTagNameNS(
      'http://www.omg.org/spec/BPMN/20100524/DI', 'BPMNDiagram'
    );
    if (diagrams.length === 0) throw new Error('no diagram to display');
    const name = document.getElementById('Task_1').getAttribute('name');
    window.bpmnImports.push(name);
    if (name === 'Superseded task') {
      await new Promise((resolve) => { window.releaseBpmnImport = resolve; });
    }
    this.container.textContent = name;
  }
};
"""
HOLD_WORKER_RESULTS = """
window.checkRequests = [];
window.heldResults = [];
const BrowserWorker = window.Worker;
window.Worker = class extends BrowserWorker {
  constructor(...args) {
    super(...args);
    this.addEventListener('message', (event) => {
      if (!window.holdResults) return;
      event.stopImmediatePropagation();
      window.heldResults.push(() => this.dispatchEvent(new MessageEvent('message', { data: event.data })));
    });
  }
  postMessage(message) {
    window.checkRequests.push(message);
    super.postMessage(message);
  }
};
"""
HOLD_FILE_READ = """
const readFile = File.prototype.text;
File.prototype.text = async function () {
  const text = await readFile.call(this);
  if (this.name === 'superseded.mmd') {
    await new Promise((resolve) => { window.releaseFileRead = resolve; });
  }
  return text;
};
"""


class BundleHandler(SimpleHTTPRequestHandler):
    def do_GET(self) -> None:
        if self.server.runtime_missing and urlsplit(self.path).path.endswith(
            "/pyodide.mjs"
        ):
            self.send_error(404, "Simulated missing runtime asset")
        else:
            super().do_GET()

    def log_message(self, format: str, *args: Any) -> None:
        pass


class BrowserSmoke(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        dist = ROOT / "dist"
        if not (dist / "web" / "checker" / "manifest.json").is_file():
            raise RuntimeError("Build the site first with python scripts/build_web.py")

        server = ThreadingHTTPServer(
            ("127.0.0.1", 0), partial(BundleHandler, directory=dist)
        )
        cls.server = server
        server.runtime_missing = False
        cls.addClassCleanup(server.server_close)
        thread = Thread(target=server.serve_forever, daemon=True)
        thread.start()
        cls.addClassCleanup(thread.join)
        cls.addClassCleanup(server.shutdown)
        cls.url = f"http://127.0.0.1:{server.server_port}/web/"
        playwright = cls.enterClassContext(sync_playwright())
        cls.browser = playwright.chromium.launch(
            executable_path=os.environ.get("CWP_CHROMIUM_EXECUTABLE")
        )
        cls.addClassCleanup(cls.browser.close)

    def setUp(self) -> None:
        self.server.runtime_missing = False
        self.context = self.browser.new_context()
        self.addCleanup(self.context.close)
        self.context.set_default_timeout(15_000)
        self.page = self.context.new_page()
        self.posts = []
        self.page.route(LAMBDA, self.fulfill_lambda)
        self.page.route(
            MERMAID,
            lambda route: route.fulfill(
                content_type="application/javascript", body=PREVIEW_SCRIPT
            ),
        )
        self.page.route(BPMN_ASSETS, self.fulfill_bpmn_asset)

    def fulfill_bpmn_asset(self, route) -> None:
        if route.request.url.endswith(".js"):
            route.fulfill(
                content_type="application/javascript", body=BPMN_VIEWER_SCRIPT
            )
        else:
            route.fulfill(content_type="text/css", body="")

    def fulfill_lambda(self, route) -> None:
        headers = {
            "Access-Control-Allow-Origin": "*",
            "Access-Control-Allow-Headers": "Content-Type",
            "Access-Control-Allow-Methods": "POST",
        }
        if route.request.method == "OPTIONS":
            route.fulfill(status=204, headers=headers)
            return
        self.assertEqual(route.request.method, "POST")
        self.posts.append(route.request.post_data_json)
        route.fulfill(
            status=200,
            headers=headers,
            json={"spin_report": REPORT, "promela": "init { skip }"},
        )

    def fixture(self, name: str) -> str:
        return (FIXTURES / name).read_bytes().decode()

    def upload(self, kind: str, name: str, text: str | None = None) -> None:
        self.page.locator(f"#{kind}Data").set_input_files(
            {
                "name": name,
                "mimeType": "text/plain",
                "buffer": (self.fixture(name) if text is None else text).encode(),
            }
        )

    def upload_valid(self) -> None:
        self.upload("state", "state.mmd")
        self.upload("cwp", "cwp.mmd")
        self.upload("bpmn", "test_bpmn.bpmn")

    def edit(self, editor_id: str, source: str) -> None:
        self.page.locator(f"#{editor_id}").evaluate(
            """(editor, source) => {
                editor.value = source;
                editor.dispatchEvent(new InputEvent('input', { bubbles: true }));
            }""",
            source,
        )

    def diagnostics(self, kind: str):
        return self.page.locator(f"#{kind}Diagnostics")

    def expect_checks(self, kind: str, syntax: str, typecheck: str) -> None:
        indicators = self.diagnostics(kind).get_by_role("img")
        expect(indicators).to_have_count(2, timeout=30_000)
        expect(indicators.nth(0)).to_have_accessible_name(f"Syntax {syntax}")
        expect(indicators.nth(1)).to_have_accessible_name(f"Typecheck {typecheck}")

    def expect_passes(self) -> None:
        for kind in ("state", "cwp", "bpmn"):
            self.expect_checks(kind, "passed", "passed")

    def run_verification(self) -> None:
        self.page.get_by_role("button", name="Run verification").click()
        expect(self.page.locator("#spinReport")).to_have_text(REPORT)
        expect(self.page.locator("#statusContainer")).to_contain_text(
            "Verification complete"
        )

    def test_states_errors_and_utf16_positions(self) -> None:
        # A preview failure must leave the real checker operational.
        self.page.route(MERMAID, lambda route: route.abort())
        self.page.goto(self.url)
        self.upload("cwp", "cwp.mmd")
        self.upload("bpmn", "test_bpmn.bpmn")
        expect(self.page.locator("#mermaidPreview")).to_contain_text("Could not render")
        for kind in ("cwp", "bpmn"):
            self.expect_checks(kind, "passed", "skipped")
            expect(self.diagnostics(kind)).to_contain_text(
                "Upload a Mermaid State file for typechecking."
            )

        self.upload("state", "invalid.mmd", "")
        self.expect_checks("state", "failed", "incomplete")
        for kind in ("cwp", "bpmn"):
            expect(self.diagnostics(kind)).to_contain_text(
                "Fix the State file to enable typechecking."
            )

        state_marker = self.page.locator("#stateMmdContainer .editor-error-point")
        expect(state_marker).to_have_count(1)
        expect(state_marker).to_have_css("width", "2px")
        self.edit("stateMmdText", self.fixture("state.mmd"))
        expect(state_marker).to_have_count(0)
        self.expect_passes()

        cwp = (
            self.fixture("cwp.mmd")
            .replace("stateDiagram-v2\n", "stateDiagram-v2\n    %% 😀\n")
            .replace("x <= 5", "x + )")
        )
        self.edit("mmdText", cwp)
        self.expect_checks("cwp", "failed", "incomplete")
        expect(
            self.page.locator(
                ".source-editor + #cwpDiagnostics:has(li) + .preview-wrap"
            )
        ).to_be_visible()
        marker = self.page.locator("#mmdContainer .editor-error-mark")
        expect(marker).to_have_count(1)
        expect(marker).to_be_visible()
        self.assertGreater(marker.bounding_box()["width"], 2)
        self.diagnostics("cwp").get_by_role("button", name="Line 9, column 31").click()
        editor = self.page.locator("#mmdText")
        expect(editor).to_be_focused()
        start = len(cwp[: cwp.index(")")].encode("utf-16-le")) // 2
        self.assertEqual(
            editor.evaluate("(el) => [el.selectionStart, el.selectionEnd]"),
            [start, start + 1],
        )

        bpmn_editor = self.page.get_by_role("textbox", name="Editable BPMN XML source")
        marker = self.page.locator("#bpmnContainer .editor-error-mark")
        bpmn = self.fixture("test_bpmn.bpmn")
        expect(bpmn_editor).to_have_value(bpmn)
        self.edit("bpmnText", bpmn.replace("x &#62; 5", "x + true"))
        self.expect_checks("bpmn", "passed", "failed")
        expect(
            self.diagnostics("bpmn").locator('[data-code="FlowExpressionError"]')
        ).to_contain_text("cannot be computed")
        expect(self.diagnostics("bpmn")).to_contain_text("Line 18, column 37")
        expect(marker).to_have_class("editor-error-mark editor-error-point")

        # The emoji precedes the error on the same line in a CRLF upload.
        xml = bpmn.replace('name="x &#62; 5"', 'data-label="😀" name="1 + &#41;"')
        uploaded_xml = xml.replace("\n", "\r\n")
        self.upload("bpmn", "range.xml", uploaded_xml)
        expect(bpmn_editor).to_have_value(xml)
        self.expect_checks("bpmn", "failed", "incomplete")
        expect(marker).to_have_count(1)
        self.assertGreater(marker.bounding_box()["width"], 2)
        prefix = xml.split("&#41;")[0]
        lines = prefix.split("\n")
        column = len(lines[-1].encode("utf-16-le")) // 2 + 1
        self.diagnostics("bpmn").get_by_role(
            "button", name=f"Line {len(lines)}, column {column}"
        ).click()
        expect(bpmn_editor).to_be_focused()
        start = len(prefix.encode("utf-16-le")) // 2
        self.assertEqual(
            bpmn_editor.evaluate(
                "(editor) => [editor.selectionStart, editor.selectionEnd]"
            ),
            [start, start + len("&#41;")],
        )
        self.assertEqual(self.posts, [])

        self.run_verification()
        expected = {
            "state": self.fixture("state.mmd"),
            "cwp": cwp,
            "bpmn": uploaded_xml,
        }
        self.assertEqual(self.posts, [expected])

        updated = xml.replace("1 + &#41;", "x &#62; 5")
        self.edit("bpmnText", updated)
        expect(marker).to_have_count(0)
        self.expect_checks("bpmn", "passed", "passed")
        self.run_verification()
        self.assertEqual(self.posts, [expected, {**expected, "bpmn": updated}])

    def test_independent_uploads_and_mermaid_zoom(self) -> None:
        self.page.goto(self.url)
        for kind in ("state", "cwp", "bpmn"):
            expect(self.page.locator(f"#{kind}Data")).to_be_visible()

        self.upload("cwp", "cwp.mmd")
        self.upload("bpmn", "test_bpmn.bpmn")
        expect(self.page.locator("#cwpUploadCard #mmdText")).to_be_visible()
        expect(self.page.locator("#bpmnUploadCard #bpmnText")).to_be_visible()
        self.upload("state", "state.mmd")
        expect(self.page.locator("#stateUploadCard #stateMmdText")).to_be_visible()
        self.expect_passes()
        for kind in ("state", "cwp"):
            expect(
                self.page.locator(
                    f".source-editor + #{kind}Diagnostics + .preview-wrap"
                )
            ).to_be_visible()
            checks = self.diagnostics(kind).locator('.check-icon[data-status="passed"]')
            expect(checks).to_have_count(2)
            self.assertEqual(
                checks.first.evaluate(
                    "(icon) => getComputedStyle(icon, '::before').borderBottomWidth"
                ),
                "2px",
            )
            expect(self.diagnostics(kind)).not_to_contain_text("passed")
        expect(self.page.locator(".source-editor + #bpmnDiagnostics")).to_be_visible()

        cwp_svg = self.page.locator("#mermaidPreview svg")
        state_svg = self.page.locator("#stateMermaidPreview svg")
        cwp_level = self.page.locator("#mmdContainer .zoom-level")
        state_level = self.page.locator("#stateMmdContainer .zoom-level")
        expect(cwp_svg).to_have_css("width", "320px")
        expect(state_svg).to_have_css("width", "320px")

        self.page.get_by_role("button", name="Zoom in CWP preview").click()
        expect(cwp_level).to_have_text("125%")
        expect(cwp_svg).to_have_css("width", "400px")
        expect(state_level).to_have_text("100%")
        expect(state_svg).to_have_css("width", "320px")

        previous_render = cwp_svg.get_attribute("id")
        self.edit("mmdText", self.fixture("cwp.mmd") + "\n%% Zoom persists\n")
        expect(cwp_svg).not_to_have_attribute("id", previous_render)
        expect(cwp_svg).to_have_css("width", "400px")
        self.page.get_by_role("button", name="Reset CWP preview zoom").click()
        expect(cwp_level).to_have_text("100%")
        expect(cwp_svg).to_have_css("width", "320px")

        zoom_out = self.page.get_by_role("button", name="Zoom out State preview")
        zoom_out.click()
        zoom_out.click()
        expect(zoom_out).to_be_disabled()
        expect(state_level).to_have_text("50%")
        expect(state_svg).to_have_css("width", "160px")

    def test_bpmn_preview_updates_and_discards_superseded_import(self) -> None:
        self.page.goto(self.url)
        source = self.fixture("test_bpmn.bpmn")
        preview = self.page.locator("#bpmnPreview")
        status = self.page.locator("#bpmnPreviewStatus")
        fit = self.page.get_by_role("button", name="Fit BPMN preview")

        self.upload(
            "bpmn", "superseded.bpmn", source.replace("Increment_x", "Superseded task")
        )
        self.page.wait_for_function("typeof releaseBpmnImport === 'function'")
        self.upload("bpmn", "latest.bpmn", source)
        expect(self.page.locator("#bpmnText")).to_have_value(source)
        expect(
            self.page.locator(".source-editor + #bpmnDiagnostics + .preview-wrap")
        ).to_be_visible()
        expect(preview).to_be_hidden()
        expect(fit).to_be_disabled()
        self.assertEqual(self.page.evaluate("bpmnImports"), ["Superseded task"])
        self.page.evaluate("releaseBpmnImport()")
        expect(preview).to_have_text("Increment_x")
        expect(preview).to_be_visible()
        expect(fit).to_be_enabled()

        self.edit("bpmnText", "")
        expect(status).to_have_text("Add BPMN XML to see a preview.")
        expect(preview).to_be_hidden()

        self.edit("bpmnText", "<definitions>")
        expect(status).to_contain_text("Invalid XML")
        expect(preview).to_be_hidden()
        expect(fit).to_be_disabled()

        self.edit(
            "bpmnText", source.split("  <bpmndi:BPMNDiagram", 1)[0] + "</definitions>"
        )
        expect(status).to_contain_text("BPMN diagram layout data")
        expect(preview).to_be_hidden()

        self.edit("bpmnText", source.replace("Increment_x", "Edited task"))
        expect(preview).to_have_text("Edited task")
        expect(preview).to_be_visible()
        expect(status).to_be_empty()
        expect(fit).to_be_enabled()

        self.page.locator("#bpmnData").set_input_files([])
        expect(self.page.locator("#bpmnContainer")).to_be_hidden()

    def test_bpmn_viewer_load_failure_keeps_verification_available(self) -> None:
        self.page.route(BPMN_ASSETS, lambda route: route.abort())
        self.page.goto(self.url)
        self.upload_valid()
        expect(self.page.locator("#bpmnPreviewStatus")).to_contain_text(
            "Could not load the BPMN viewer"
        )
        self.expect_passes()
        self.run_verification()
        self.assertEqual(self.posts[0]["bpmn"], self.fixture("test_bpmn.bpmn"))

        self.page.unroute(BPMN_ASSETS)
        self.page.route(BPMN_ASSETS, self.fulfill_bpmn_asset)
        self.edit("bpmnText", self.fixture("test_bpmn.bpmn") + "\n")
        expect(self.page.locator("#bpmnPreview")).to_be_visible()

    def test_highlights_follow_editor_scroll_and_resize(self) -> None:
        self.page.goto(self.url)
        self.upload("state", "state.mmd")
        cwp = (
            self.fixture("cwp.mmd")
            .replace(
                "stateDiagram-v2\n",
                "stateDiagram-v2\n    %% "
                + "long comment " * 30
                + "\n"
                + "    %% scrolling\n" * 18,
            )
            .replace("x <= 5", "x + )")
        )
        self.upload("cwp", "long.mmd", cwp)
        marker = self.page.locator("#mmdContainer .editor-error-mark")
        expect(marker).to_have_count(1, timeout=30_000)
        original_top = marker.evaluate("(mark) => parseFloat(mark.style.top)")

        self.page.set_viewport_size({"width": 430, "height": 800})
        self.page.wait_for_function(
            """(originalTop) => parseFloat(
                document.querySelector('#mmdContainer .editor-error-mark').style.top
            ) > originalTop""",
            arg=original_top,
        )

        editor = self.page.locator("#mmdText")
        editor.evaluate("(editor) => { editor.scrollTop = editor.scrollHeight; }")
        self.page.wait_for_function("""
            () => {
                const layer = document.querySelector('#mmdContainer .editor-highlight-layer');
                const mark = layer.querySelector('.editor-error-mark').getBoundingClientRect();
                const viewport = layer.getBoundingClientRect();
                return mark.top >= viewport.top && mark.bottom <= viewport.bottom;
            }
        """)
        heights = editor.evaluate("""editor => [
            editor.scrollHeight,
            editor.previousElementSibling.firstElementChild.offsetHeight,
        ]""")
        self.assertAlmostEqual(heights[0], heights[1], delta=1)

        self.upload("cwp", "cwp.mmd")
        expect(marker).to_have_count(0)
        self.expect_checks("cwp", "passed", "passed")

    def test_rapid_edits_and_replaced_upload(self) -> None:
        self.page.add_init_script(HOLD_WORKER_RESULTS + HOLD_FILE_READ)
        self.page.clock.install()
        self.page.goto(self.url)
        self.upload_valid()
        self.expect_passes()
        self.assertEqual(len(self.page.workers), 1)
        count = self.page.evaluate("checkRequests.length")
        self.page.evaluate("window.holdResults = true")
        self.edit("stateMmdText", "classDiagram\n class {")
        self.page.clock.run_for(350)
        self.page.wait_for_function("heldResults.length === 1")

        self.edit("stateMmdText", "classDiagram\n class x")
        self.edit("stateMmdText", self.fixture("state.mmd") + "\n")
        self.page.clock.run_for(349)
        self.assertEqual(self.page.evaluate("checkRequests.length"), count + 1)
        self.page.clock.run_for(1)
        # The worker is still busy from the page's point of view.
        self.assertEqual(self.page.evaluate("checkRequests.length"), count + 1)
        stale = self.page.evaluate("""
          () => {
            window.holdResults = false;
            heldResults.shift()();
            return document.querySelector('#stateDiagnostics [data-code]') !== null;
          }
        """)
        self.assertFalse(stale)
        self.expect_passes()
        self.assertEqual(self.page.evaluate("checkRequests.length"), count + 2)
        self.assertEqual(len(self.page.workers), 1)

        self.upload("cwp", "superseded.mmd", "invalid diagram")
        self.page.wait_for_function("typeof releaseFileRead === 'function'")
        self.assertEqual(self.posts, [])
        self.page.get_by_role("button", name="Run verification").click()
        expect(self.page.locator("#statusContainer")).to_have_text(
            "Running verification…"
        )
        self.assertEqual(self.posts, [])

        self.upload("cwp", "cwp.mmd")
        self.expect_passes()
        expect(self.page.locator("#spinReport")).to_have_text(REPORT)
        self.assertEqual(
            self.posts,
            [
                {
                    "state": self.fixture("state.mmd") + "\n",
                    "cwp": self.fixture("cwp.mmd"),
                    "bpmn": self.fixture("test_bpmn.bpmn"),
                }
            ],
        )

        count = self.page.evaluate("checkRequests.length")
        self.page.evaluate("releaseFileRead()")
        self.expect_passes()
        self.assertEqual(self.page.evaluate("checkRequests.length"), count)
        expect(self.page.locator("#mmdText")).to_have_value(self.fixture("cwp.mmd"))

    def test_retry_missing_runtime_and_timeout(self) -> None:
        self.server.runtime_missing = True
        self.page.add_init_script(HOLD_WORKER_RESULTS)
        self.page.clock.install()
        self.page.goto(self.url)
        self.upload_valid()
        expect(self.page.locator("#checkerStatus")).to_have_text(
            "The local checker could not load."
        )
        expect(self.page.locator("#mermaidPreview svg")).to_be_visible()
        updated = self.fixture("state.mmd") + "%% Latest State edit\n"
        self.edit("stateMmdText", updated)
        self.assertEqual(self.posts, [])
        self.run_verification()
        self.assertEqual(
            self.posts,
            [
                {
                    "state": updated,
                    "cwp": self.fixture("cwp.mmd"),
                    "bpmn": self.fixture("test_bpmn.bpmn"),
                }
            ],
        )

        self.server.runtime_missing = False
        retry = self.page.get_by_role("button", name="Retry local checks")
        retry.click()
        self.expect_passes()

        self.page.evaluate("window.holdResults = true")
        self.edit("stateMmdText", updated + "\n")
        self.page.clock.run_for(350)
        self.page.wait_for_function("heldResults.length === 1")
        self.page.clock.fast_forward(30_000)
        expect(self.page.locator("#checkerStatus")).to_have_text(
            "The local checker timed out."
        )

        self.page.evaluate("window.holdResults = false")
        retry.click()
        self.expect_passes()
        self.assertEqual(len(self.posts), 1)

    def test_legacy_files_are_available_for_verification(self) -> None:
        self.page.goto(self.url)
        self.upload("state", "state.txt")
        self.upload("cwp", "test_cwp.xml")
        for kind in ("cwp", "state"):
            expect(self.diagnostics(kind)).to_have_text(
                "Legacy format available for verification."
            )
        self.assertEqual(self.page.workers, [])
        expect(self.page.locator("#stateMmdContainer")).to_be_hidden()
        expect(self.page.locator("#mmdContainer")).to_be_hidden()
        expect(self.page.locator("#bpmnContainer")).to_be_hidden()

        self.upload("bpmn", "test_bpmn.bpmn")
        self.expect_checks("bpmn", "passed", "skipped")
        expect(self.diagnostics("bpmn")).to_contain_text(
            "Upload a Mermaid State file for typechecking."
        )
        self.assertEqual(self.posts, [])
        self.run_verification()
        self.assertEqual(
            self.posts,
            [
                {
                    "state": self.fixture("state.txt"),
                    "cwp": self.fixture("test_cwp.xml"),
                    "bpmn": self.fixture("test_bpmn.bpmn"),
                }
            ],
        )


if __name__ == "__main__":
    unittest.main()
