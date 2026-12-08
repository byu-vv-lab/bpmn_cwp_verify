# type: ignore
import json
import re
import sys
from pathlib import Path

import pytest

from bpmncwpverify.cli import check


@pytest.fixture
def source_files(tmp_path):
    resources = Path(__file__).parent / "resources" / "simple_example"
    files = {}
    for source, filename in (
        ("state", "state.mmd"),
        ("cwp", "cwp.mmd"),
        ("bpmn", "test_bpmn.bpmn"),
    ):
        path = tmp_path / filename
        path.write_text((resources / filename).read_text())
        files[source] = path
    return files


@pytest.fixture
def run_check(source_files, monkeypatch, capsys):
    def run(*args):
        monkeypatch.setattr(
            sys, "argv", ["check", *(str(source_files.get(arg, arg)) for arg in args)]
        )
        status = check()
        return status, capsys.readouterr()

    return run


def replace_source(source_files, source, old, new):
    path = source_files[source]
    text = path.read_text()
    assert old in text
    path.write_text(text.replace(old, new))


@pytest.mark.parametrize(
    "args",
    [
        ("state",),
        ("state", "cwp"),
        ("state", "--bpmn", "bpmn"),
        ("state", "cwp", "bpmn"),
        ("state", "--cwp", "cwp", "--bpmn", "bpmn"),
    ],
)
def test_valid_sources_with_state_succeed(run_check, args):
    status, output = run_check(*args)

    assert status == 0
    assert output.out == "No errors found.\n"
    assert output.err == ""


@pytest.mark.parametrize(
    "args",
    [("--cwp", "cwp"), ("--bpmn", "bpmn"), ("--cwp", "cwp", "--bpmn", "bpmn")],
)
def test_valid_sources_without_state_report_skipped_checks(run_check, args):
    status, output = run_check(*args)

    assert status == 0
    assert output.out == (
        "No syntax errors found. "
        "State-dependent checks skipped (no state file provided).\n"
    )
    assert output.err == ""


@pytest.mark.parametrize(
    "args, message",
    [
        ((), "provide at least one state, CWP, or BPMN file"),
        (("--json",), "provide at least one state, CWP, or BPMN file"),
        (
            ("state", "cwp", "--cwp", "cwp"),
            "provide CWP either positionally or with --cwp",
        ),
        (
            ("state", "cwp", "bpmn", "--bpmn", "bpmn"),
            "provide BPMN either positionally or with --bpmn",
        ),
        (("--cwp",), "expected one argument"),
        (("--bpmn",), "expected one argument"),
        (("--cloud",), "unrecognized arguments: --cloud"),
    ],
)
def test_invalid_arguments_exit_with_usage_error(run_check, capsys, args, message):
    with pytest.raises(SystemExit) as exc_info:
        run_check(*args)

    assert exc_info.value.code == 2
    output = capsys.readouterr()
    assert message in output.err
    assert output.out == ""


@pytest.mark.parametrize("source", ["state", "cwp", "bpmn"])
def test_missing_source_file_returns_failure(source_files, run_check, source):
    source_files[source].unlink()

    status, output = run_check("state", "cwp", "bpmn")

    assert status == 1
    assert "FILE ERROR" in output.out
    assert str(source_files[source]) in output.out
    assert "No errors found" not in output.out
    assert output.err == ""


@pytest.mark.parametrize("state_args", [(), ("state",)])
def test_json_success_reports_checks_per_document(run_check, state_args):
    status, output = run_check("--json", *state_args, "--cwp", "cwp")

    assert status == 0
    documents = json.loads(output.out)["documents"]
    assert documents.keys() == {"cwp", *state_args}
    assert documents["cwp"] == {
        "syntax": "passed",
        "typecheck": "passed" if state_args else "skipped",
        "skipReason": None if state_args else "missing_state",
        "diagnostics": [],
    }
    assert output.err == ""


def test_json_reports_diagnostics_for_multiple_sources(source_files, run_check):
    replace_source(source_files, "cwp", ": x = 0", "")
    replace_source(source_files, "bpmn", "x &#62; 5", "x + true")

    status, output = run_check("--json", "state", "cwp", "bpmn")

    assert status == 1
    documents = json.loads(output.out)["documents"]
    assert documents["state"]["typecheck"] == "passed"
    (cwp,) = documents["cwp"]["diagnostics"]
    (bpmn,) = documents["bpmn"]["diagnostics"]
    assert cwp.keys() == bpmn.keys() == {"code", "message", "range"}
    assert cwp["code"] == "UnassignedVariableError"
    assert "variable x was never assigned" in cwp["message"]
    assert cwp["range"] is None
    assert (documents["bpmn"]["syntax"], documents["bpmn"]["typecheck"]) == (
        "passed",
        "failed",
    )
    assert bpmn["code"] == "FlowExpressionError"
    assert "cannot be computed" in bpmn["message"]
    offset = source_files["bpmn"].read_text().index("x + true")
    assert bpmn["range"] == {"start": offset, "end": offset}
    assert output.err == ""


def test_json_reports_missing_file_and_checks_other_inputs(source_files, run_check):
    source_files["state"].unlink()

    status, output = run_check("--json", "state", "--bpmn", "bpmn")

    assert status == 1
    documents = json.loads(output.out)["documents"]
    state = documents["state"]
    assert (state["syntax"], state["typecheck"]) == ("incomplete", "incomplete")
    (diagnostic,) = state["diagnostics"]
    assert diagnostic["code"] == "FileReadFileError"
    assert str(source_files["state"]) in diagnostic["message"]
    assert diagnostic["range"] is None
    assert documents["bpmn"]["syntax"] == "passed"
    assert documents["bpmn"]["typecheck"] == "skipped"
    assert documents["bpmn"]["skipReason"] == "invalid_state"
    assert output.err == ""


@pytest.mark.parametrize("newline", ["\r\n", "\r"])
def test_json_reports_utf16_ranges_in_original_text(source_files, run_check, newline):
    bpmn = (
        f'<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL">{newline}'
        '<process><sequenceFlow id="😀" name="1 + &#41;"/>'
        '<sequenceFlow name="2 +"/></process></definitions>'
    )
    source_files["bpmn"].write_bytes(bpmn.encode("utf-8"))
    source_files["state"].write_text("")

    status, output = run_check("--json", "state", "--bpmn", "bpmn")

    assert status == 1
    documents = json.loads(output.out)["documents"]
    assert documents["state"]["syntax"] == "failed"
    assert documents["state"]["diagnostics"][0]["range"] == {"start": 0, "end": 0}
    assert documents["bpmn"]["syntax"] == "failed"
    assert documents["bpmn"]["skipReason"] == "invalid_state"
    diagnostics = documents["bpmn"]["diagnostics"]
    assert [error["code"] for error in diagnostics] == ["ExpressionParseError"] * 2
    token = bpmn.index("&#41;") + 1  # The emoji occupies two UTF-16 code units.
    eof = bpmn.index('2 +"') + len("2 +") + 1
    assert [error["range"] for error in diagnostics] == [
        {"start": token, "end": token + len("&#41;")},
        {"start": eof, "end": eof},
    ]
    assert output.err == ""


@pytest.mark.parametrize(
    "source, text, error_class, message",
    [
        ("state", "classDiagram\n class {\n", "StateSyntaxError", "STATE SYNTAX ERROR"),
        ("cwp", "not a diagram", "CwpSyntaxError", "CWP SYNTAX ERROR"),
        ("bpmn", "<definitions>", "FileXmlParseError", "no element found"),
        (
            "bpmn",
            "<process />",
            "BpmnStructureError",
            "Expected a BPMN definitions root element",
        ),
    ],
)
def test_invalid_source_reports_path_and_location(
    source_files, run_check, source, text, error_class, message
):
    source_files[source].write_text(text)
    args = ("state",) if source == "state" else (f"--{source}", source)

    status, output = run_check(*args)

    assert status == 1
    assert re.search(
        rf"{re.escape(str(source_files[source]))}:\d+:\d+: {error_class}: \n\t",
        output.out,
    )
    assert message in output.out
    assert output.err == ""


@pytest.mark.parametrize("with_state", [False, True])
@pytest.mark.parametrize(
    "source, old, new, position",
    [
        ("cwp", "x <= 5", "x +", "8:30"),
        ("bpmn", "x &#62; 5", "x +", "18:40"),
        ("bpmn", "(x, [x], x + 1)", "x +", "9:25"),
    ],
)
def test_feel_syntax_errors_report_original_file_location(
    source_files, run_check, with_state, source, old, new, position
):
    replace_source(source_files, source, old, new)
    args = ("state",) if with_state else ()

    status, output = run_check(*args, f"--{source}", source)

    assert status == 1
    assert f"{source_files[source]}:{position}: ExpressionParseError:" in output.out
    assert "Error while parsing expression" in output.out
    assert output.err == ""


@pytest.mark.parametrize(
    "source, old, new, error_class, message, position",
    [
        (
            "cwp",
            "x <= 5",
            "x + true",
            "ExpressionComputationCompatabilityError",
            "cannot be computed",
            "8:27",
        ),
        (
            "cwp",
            "x <= 5",
            "x + 1",
            "FlowExpressionError",
            "Transition guard must evaluate to a bool",
            "8:27",
        ),
        (
            "cwp",
            "x = 0",
            "x = true",
            "TypingAssignCompatabilityError",
            "cannot by assigned",
            "6:20",
        ),
        (
            "bpmn",
            "(x, [x], x + 1)",
            "(x, [x], true)",
            "TypingAssignCompatabilityError",
            "cannot by assigned",
            "9:22",
        ),
        (
            "bpmn",
            "x &#62; 5",
            "x + true",
            "FlowExpressionError",
            "cannot be computed",
            "18:37",
        ),
        (
            "bpmn",
            "x &#62; 5",
            "x + 1",
            "FlowExpressionError",
            "Flow expression must evaluate to a bool",
            "18:37",
        ),
    ],
)
def test_type_errors_require_state_and_report_original_file_location(
    source_files, run_check, source, old, new, error_class, message, position
):
    replace_source(source_files, source, old, new)

    syntax_status, syntax_output = run_check(f"--{source}", source)
    assert syntax_status == 0
    assert "State-dependent checks skipped" in syntax_output.out

    status, output = run_check("state", f"--{source}", source)

    assert status == 1
    assert f"{source_files[source]}:{position}: {error_class}:" in output.out
    assert message in output.out
    assert output.err == ""


@pytest.mark.parametrize("attribute", ["sourceRef", "targetRef"])
def test_missing_bpmn_flow_reference_is_reported(source_files, run_check, attribute):
    replace_source(source_files, "bpmn", f'{attribute}="Task_1"', "")

    status, output = run_check("state", "--bpmn", "bpmn")

    assert status == 1
    assert "BpmnStructureError:" in output.out
    assert f"Missing required '{attribute}' attribute" in output.out
    assert output.err == ""


def test_missing_bpmn_element_id_is_reported(source_files, run_check):
    replace_source(source_files, "bpmn", 'id="Task_1"', "")

    status, output = run_check("state", "--bpmn", "bpmn")

    assert status == 1
    assert f"{source_files['bpmn']}: BpmnStructureError:" in output.out
    assert "Missing required 'id' attribute" in output.out
    assert output.err == ""


def test_error_without_location_is_reported(source_files, run_check):
    replace_source(source_files, "cwp", ": x = 0", "")

    status, output = run_check("state", "cwp")

    assert status == 1
    assert f"{source_files['cwp']}: UnassignedVariableError:" in output.out
    assert "variable x was never assigned" in output.out
    assert output.err == ""


def test_invalid_state_does_not_prevent_other_sources_being_checked(
    source_files, run_check
):
    source_files["state"].write_text("classDiagram\n class {\n")
    source_files["cwp"].write_text("not a diagram")
    source_files["bpmn"].write_text("<definitions>")

    status, output = run_check("state", "cwp", "bpmn")

    assert status == 1
    for source, error_class in (
        ("state", "StateSyntaxError"),
        ("cwp", "CwpSyntaxError"),
        ("bpmn", "FileXmlParseError"),
    ):
        assert str(source_files[source]) in output.out
        assert f"{error_class}:" in output.out
    assert "No errors found" not in output.out
    assert output.err == ""


def test_check_reports_multiple_state_declaration_errors(source_files, run_check):
    source_files["state"].write_text(
        "classDiagram\n"
        "class x { <<variable>> int }\n"
        "class y { <<variable>> int }\n"
        "class x { <<variable>> int }\n"
        "class y { <<variable>> int }\n"
    )

    status, output = run_check("--json", "state")

    assert status == 1
    state = json.loads(output.out)["documents"]["state"]
    text = source_files["state"].read_text()
    assert (state["syntax"], state["typecheck"]) == ("passed", "failed")
    assert [(error["code"], error["range"]) for error in state["diagnostics"]] == [
        ("StateMultipleDefinitionError", {"start": offset, "end": offset})
        for offset in (text.rindex("class x") + 6, text.rindex("class y") + 6)
    ]
    assert output.err == ""


def test_check_reports_multiple_cwp_guard_errors(source_files, run_check):
    replace_source(source_files, "cwp", "x <= 5", "x + true")
    replace_source(source_files, "cwp", "x > 5", "x + 1")

    status, output = run_check("state", "cwp")

    assert status == 1
    headers = [
        line for line in output.out.splitlines() if line and not line[0].isspace()
    ]
    assert headers == [
        f"{source_files['cwp']}:8:27: ExpressionComputationCompatabilityError: ",
        f"{source_files['cwp']}:10:25: FlowExpressionError: ",
    ]
    assert output.err == ""


def test_check_reports_bpmn_behavior_and_guard_errors(source_files, run_check):
    replace_source(source_files, "bpmn", "(x, [x], x + 1)", "(x, [x], true)")
    replace_source(source_files, "bpmn", "x &#60;=5", "x + true")

    status, output = run_check("--json", "state", "--bpmn", "bpmn")

    assert status == 1
    diagnostics = json.loads(output.out)["documents"]["bpmn"]["diagnostics"]
    text = source_files["bpmn"].read_text()
    assert [error["code"] for error in diagnostics] == [
        "TypingAssignCompatabilityError",
        "FlowExpressionError",
    ]
    assert [error["range"] for error in diagnostics] == [
        {"start": offset, "end": offset}
        for offset in (text.index("(x, [x], true)"), text.index("x + true"))
    ]
    assert output.err == ""


def test_syntax_check_collects_multiple_feel_errors(source_files, run_check):
    replace_source(source_files, "cwp", "x <= 5", "x +")
    replace_source(source_files, "bpmn", "x &#62; 5", "x +")
    replace_source(source_files, "bpmn", "(x, [x], x + 1)", "x +")

    status, output = run_check("--cwp", "cwp", "--bpmn", "bpmn")

    assert status == 1
    assert output.out.count("ExpressionParseError:") == 3
    assert f"{source_files['cwp']}:8:30:" in output.out
    assert f"{source_files['bpmn']}:9:25:" in output.out
    assert f"{source_files['bpmn']}:18:40:" in output.out
    assert output.err == ""


@pytest.mark.parametrize("with_state", [False, True])
def test_public_bpmn_process_is_skipped(source_files, run_check, with_state):
    replace_source(source_files, "bpmn", "(x, [x], x + 1)", "x +")
    replace_source(source_files, "bpmn", 'isExecutable="true"', 'processType="Public"')
    args = ("state",) if with_state else ()

    status, output = run_check(*args, "--bpmn", "bpmn")

    assert status == 0
    assert "Error:" not in output.out
    assert output.err == ""
