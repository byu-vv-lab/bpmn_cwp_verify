#!/usr/bin/env python3
"""Build the static frontend and its self-hosted Python checker."""

import hashlib
import json
import shutil
import subprocess
import sys
import tarfile
from pathlib import Path
from tempfile import TemporaryDirectory
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / "dist" / "web"
PYODIDE_VERSION = "314.0.8"
PYODIDE_ARCHIVE = f"pyodide-core-{PYODIDE_VERSION}.tar.bz2"
PYODIDE_SHA256 = "ff3e5f9d9bc8e98ff30b99515535fc24d375994f47a978c61975d653e162ca37"
RUNTIME_FILES = (
    "pyodide.mjs",
    "pyodide.asm.mjs",
    "pyodide.asm.wasm",
    "pyodide-lock.json",
    "python_stdlib.zip",
)


def download(url: str, destination: Path) -> None:
    with urlopen(url, timeout=60) as response, destination.open("wb") as output:
        shutil.copyfileobj(response, output)


def pip(*args: str) -> None:
    subprocess.run([sys.executable, "-m", "pip", *args], cwd=ROOT, check=True)


def bundle_runtime(destination: Path, work: Path) -> None:
    archive = work / PYODIDE_ARCHIVE
    download(
        f"https://github.com/pyodide/pyodide/releases/download/"
        f"{PYODIDE_VERSION}/{PYODIDE_ARCHIVE}",
        archive,
    )
    if hashlib.sha256(archive.read_bytes()).hexdigest() != PYODIDE_SHA256:
        raise ValueError("Pyodide core archive did not match its expected SHA-256")

    destination.mkdir()
    with tarfile.open(archive) as release:
        for name in RUNTIME_FILES:
            member = release.extractfile(f"pyodide/{name}")
            if member is None:
                raise ValueError(f"Missing runtime file: {name}")
            with member, (destination / name).open("wb") as output:
                shutil.copyfileobj(member, output)

    python_version = json.loads((destination / "pyodide-lock.json").read_text())[
        "info"
    ]["python"]
    download(
        f"https://raw.githubusercontent.com/pyodide/pyodide/{PYODIDE_VERSION}/LICENSE",
        destination / "PYODIDE-LICENSE",
    )
    download(
        f"https://raw.githubusercontent.com/python/cpython/v{python_version}/LICENSE",
        destination / "CPYTHON-LICENSE",
    )


def main() -> None:
    OUTPUT.parent.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=OUTPUT.parent) as temporary:
        work = Path(temporary)
        bundle = work / "web"
        shutil.copytree(ROOT / "src" / "bpmncwpverify" / "web", bundle)
        shutil.copyfile(bundle / "mainPage.html", bundle / "index.html")

        assets = work / "assets"
        assets.mkdir()
        wheels = assets / "wheels"
        wheels.mkdir()
        # Build from the current sources in a clean directory so an earlier
        # setuptools build cannot leave old files in the browser wheel.
        project = work / "project"
        project.mkdir()
        for name in ("pyproject.toml", "README.md", "LICENSE"):
            shutil.copyfile(ROOT / name, project / name)
        shutil.copytree(
            ROOT / "src",
            project / "src",
            ignore=shutil.ignore_patterns("__pycache__", "*.egg-info"),
        )
        pip("wheel", "--no-deps", "--wheel-dir", str(wheels), str(project))
        pip(
            "download",
            "--no-deps",
            "--only-binary=:all:",
            "--platform",
            "any",
            "--abi",
            "none",
            "--dest",
            str(wheels),
            "--requirement",
            str(ROOT / "scripts" / "web-checker-requirements.txt"),
        )
        bundle_runtime(assets / "pyodide", work)

        # The wheel version can stay the same across checkouts. Give the asset
        # directory a new URL whenever the wheel or runtime contents change.
        digest = hashlib.sha256()
        for asset in sorted(assets.glob("*/*")):
            digest.update(asset.name.encode())
            digest.update(hashlib.sha256(asset.read_bytes()).digest())

        checker = bundle / "checker"
        asset_path = Path("assets") / digest.hexdigest()
        (checker / "assets").mkdir(parents=True)
        assets.rename(checker / asset_path)
        manifest = {
            "pyodide": (asset_path / "pyodide" / "pyodide.mjs").as_posix(),
            "wheels": [
                path.relative_to(checker).as_posix()
                for path in sorted((checker / asset_path / "wheels").glob("*.whl"))
            ],
        }
        (checker / "manifest.json").write_text(
            json.dumps(manifest, indent=2) + "\n", encoding="utf-8"
        )

        if OUTPUT.exists():
            shutil.rmtree(OUTPUT)
        bundle.rename(OUTPUT)
    print(f"Static frontend built in {OUTPUT.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
