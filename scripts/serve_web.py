#!/usr/bin/env python3
"""Serve the built web frontend with caching for versioned checker assets."""

from argparse import ArgumentParser
from functools import partial
from http import HTTPStatus
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

BUNDLE = Path(__file__).resolve().parents[1] / "dist" / "web"
CHECKER_ASSETS = BUNDLE / "checker" / "assets"


class BundleHandler(SimpleHTTPRequestHandler):
    def send_response(self, code: int, message: str | None = None) -> None:
        super().send_response(code, message)
        path = Path(self.translate_path(self.path))
        if code >= 400:
            cache_control = "no-store"
        elif code in (
            HTTPStatus.OK,
            HTTPStatus.NOT_MODIFIED,
        ) and path.parent.is_relative_to(CHECKER_ASSETS):
            cache_control = "public, max-age=31536000, immutable"
        else:
            cache_control = "no-cache"
        self.send_header("Cache-Control", cache_control)


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bind", default="127.0.0.1", help="address to listen on")
    parser.add_argument("--port", type=int, default=3000, help="port to listen on")
    args = parser.parse_args()
    if not (BUNDLE / "index.html").is_file():
        parser.error("Build the site first with python scripts/build_web.py.")

    handler = partial(BundleHandler, directory=BUNDLE)
    with ThreadingHTTPServer((args.bind, args.port), handler) as server:
        print(
            f"Serving dist/web at http://{args.bind}:{server.server_port}/", flush=True
        )
        try:
            server.serve_forever()
        except KeyboardInterrupt:
            pass


if __name__ == "__main__":
    main()
