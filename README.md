## Developer Setup

There are two options here: `vscode` _devcontainer_ (preferred) and local using a virtual environment.

### Docker Container

This option requires `docker`, `vscode`, and the vscode _Dev Containers_ extension. The `devcontainer` is defined in the `.devcontainer/devcontainer.json` file that includes _customizations_ to install various `vscode` extensions in the `devcontainer` and a call to install additional packages on the image after creation. The post-create actions are defined in the `.devcontainer/post-create.sh` script. It configures the full development environment so there are no further actions required after the image is created.

Open the directory to use the container: `code -n bpmn_cwp_verify`. The `vscode` _Dev Containers_ extension should automatically recognize the presence of a `devcontainer` and prompt to reopen in the container. If the extension doesn't recognize the container, then open the command pallette and search for `Dev Containers: Reopen in Container`.

If the `pyproject.toml` file is changed to add new dependencies etc, then the container will need to be rebuilt: `Dev Containers: Rebuild container` (slow). It should also be possible to just reinstall the project to get the new dependencies (fast): `pip install --editable ".[dev]"`.

### Local Install

The following assume the terminal is in the root directory of the package.

  1. Create a virtual environment
      * In the root directory: `python3 -m venv .venv`
      * Activate the virtual environment: `source .venv/bin/activate`
  1. Install the package, with `dev` dependencies, in editable mode: `pip install --editable ".[dev]"`.
      * Only if above fails with missing packages:
          * `pip install --upgrade setuptools`
          * `pip install --upgrade build`
  1. Enable `pre-commit`: `pre-commit install`
      * `pre-commit run --all-files` will force the check on all files otherwise it will only check the files in the index (i.e., those that are part if the commit)

  To uninstall the package, `pip uninstall bpmn_cwp_verify`. To deactivate the virtual environment: `deactivate`.

  The package uses `setuptools` and is configured in `pyproject.toml`. If a new dependency is required (added), then please update the `pyproject.toml` file accordingly so that the install brings it down as expected. All of the `pre-commit` hooks are defined in the `.pre-commit-config.yaml`. Please update as needed. It currently uses `ruff` for linting and formatting. It uses `mypy` for static typechecking.

  If using the `mypy` vscode extension, then it is necessary to point the executable path to `.venv/bin/dmypy` for it to work correctly.

## Command-line usage

`verify` checks whether a BPMN workflow is a safe substitution for a CWP model. It requires a state definition (`.txt` or Mermaid `.mmd`), a CWP model (XML or Mermaid `.mmd`), and a BPMN workflow (BPMN XML), in that order.

```text
verify [--cloud | --cbmc] STATE_FILE CWP_FILE BPMN_FILE
```

Verification runs locally with Spin by default. Use `--cbmc` to run locally with CBMC or `--cloud` to run remotely.

`check` validates inputs without running a model checker. It accepts a Mermaid state definition, a Mermaid CWP model, and a BPMN XML workflow. Supply at least one file. With a valid state definition, `check` also checks model expressions against the declared types. Without a state file, use `--cwp`, `--bpmn`, or both to check syntax.

```sh
check state.mmd
check state.mmd cwp.mmd workflow.bpmn
check state.mmd --bpmn workflow.bpmn
check --cwp cwp.mmd --bpmn workflow.bpmn
check --json state.mmd --cwp cwp.mmd
```

Run `verify --help` or `check --help` for the full argument list.

## Generating ANTLR Stuff

To run ANTLR and generate files the following line needs to be run first in the terminal.
`export ANTLR4_TOOLS_ANTLR_VERSION=4.13.2`
After that files can be run and generated with
`antlr4 -o src/bpmncwpverify/ -Dlanguage=Python3 antlr/State.g4`
Once files are generated, `# type: ignore` needs to be put at the top of the parser file so that if clears pre-commits.

## Deployments

The simplest deployment path is the GitHub Actions workflow. After the changes you want are on `main`, create and push a new version tag:

```bash
git switch main
git pull --ff-only origin main
git tag v0.0.0-beta_X # choose a new, unused v* tag, replacing X with a new number (you can see the tag history under the github actions tag on the repo)
git push origin v0.0.0-beta_X
```

Pushing a tag matching `v*` starts [Deploy to AWS Lambda](.github/workflows/deploy-lambda.yaml). The workflow checks out the tagged commit, builds the container image, pushes it to ECR as `latest`, and updates the configured Lambda function. Check the repository's **Actions** tab and confirm the run succeeds. The workflow uses GitHub Actions OIDC to assume an AWS deployment role; it does not use your local AWS CLI profile. Repository secrets and AWS role setup are described in [docs/deployments.md](docs/deployments.md).

For manual deployment from a local AWS CLI profile, Lambda settings, IAM setup, and the legacy zip method, see [docs/deployments.md](docs/deployments.md).

If you need to deploy in other environments or need more deployment guidance, please open an issue or contribute your experience to the documentation.

### Build and serve the web frontend

From the repository root, use Python 3.12 or newer with pip. The build downloads
Pyodide 314.0.8 and the pinned checker wheels, builds this checkout's project
wheel, and writes the complete static site to `dist/web`.

```sh
python scripts/build_web.py
python -m http.server 3000 --bind 127.0.0.1 --directory dist/web
```

Open <http://127.0.0.1:3000/>. For static hosting, publish the contents of
`dist/web` together, including the `checker` directory. Serve `.mjs` files as
JavaScript and `.wasm` as `application/wasm`. The relative asset paths also work
under a site subdirectory. Rebuild the bundle whenever the frontend or checker
changes. [Pyodide deployment guide](https://pyodide.org/en/314.0.8/usage/downloading-and-deploying.html)

Upload Mermaid State or CWP (`.mmd`) to edit the source and see a live preview.
The browser checks both Mermaid documents and BPMN XML on upload and 350 ms after
edits stop. CWP and BPMN typechecking requires a valid Mermaid State definition.
Select a diagnostic's location to jump to the corresponding source in a Mermaid
editor. BPMN diagnostics show the line and column when available. The checker
runs in a local worker with bundled assets. Mermaid previews load their renderer
separately from a CDN. [Pyodide worker guide](https://pyodide.org/en/314.0.8/usage/webworker.html)

Local diagnostics are advisory. **Run verification** sends the latest source for
all three files to Lambda, including supported legacy State text and CWP XML
uploads. Use **Retry local checks** to restart a failed or timed-out worker.

#### Browser smoke test

Build the bundle first, then run the smoke suite with Playwright and Chromium.
The suite serves the built site locally and intercepts Lambda submissions.

```sh
python -m pip install playwright==1.57.0
python -m playwright install chromium
python test/web/smoke.py -v
```

Set `CWP_CHROMIUM_EXECUTABLE` to use a compatible Chromium executable already
installed on the machine.

## TODO

### Repository organization and entry points

  * Remove the hard coded paths on lines 29 and 30 of `cli/main.py` to take the relative path specified in the command line. Add runtime checks, with appropriate error messages, that all the required files (BPMN, CWP, state, etc.) are present in the supplied directory.
      1. bpmn xml file
      1. cwp xml file
      1. file definind the state
  * ~~Move the `CSVIngest`, `BMPN-Generate`, and `CWP-Generate` into the test directory~~
  * Bring over the tests that make sense and add tests as we refactor code.
  * Add an argument to indicate the output directory. Fail if the directory doesn't exist or it doesn't allow read and write permissions
  * Refactor the `src` directory to use appropriate Python package/module names (all lower-case, short, hypens, underscores are allowed)
  * Move code around so that everything to do with CWP is in cwp and everything to do with BPMN is in BPMN etc.
  * Break the `BMPN.py` into several files for flows, nodes, process, and model.
  * Write type stub files for all packages/modules to remove the `mypy` [import-untyped](https://mypy.readthedocs.io/en/latest/error_code_list.html#code-import-untyped) warnings

### Input Validation for BPMN

Add list of _best practices for BPMN_ as separate TODO items.

  * Every element has a _unique friendly name_ so that all errors are reported using the friendly name
  * Add a proper expression parser from ANTLRv4 for the FEEL language and make sure all expressions parse
  * Clearly label start/end events, activities and gates
  * Model should be symmetrical (if branching occurs, try to keep activities lined up)
  * Model should be going from left to right
  * When you can, use gateways instead of conditional flows
  * If no start event, then no end event
  * Split and join gates should have different symbols
  * XOR gates should be marked with "X"
  * Successful path should be the center path (from start gate to successful end gate)
  * If retry behavior can be avoided, do avoid
  * Each "pool" (different systems) should model one process (excluding subprocess)
  * Long empty rectangle (only with name) => collapsed pool
  * Database symbol => data storage/physical data storage
  * Document symbol => data
  * Avoid excessive use of data symbol/objects
  * Avoid changing symbol size/color
  * Task naming = verb (in infinitive form) + object
  * Subprocess naming = object + verb (nominalized)
  * Event naming = object + verb (past tense) (name the state object is leaving event), event naming should also be specific
  * Data-based exclusive gateways should be labeled with a question
  * If not possible to name gateways with question, describe conditions on the outgoing paths (when they are executed)
  * Pool should have same name as process
  * If pool has +1 lane, then each lane should be named its role name given to them by the organization or system name
  * Capitalize where you would normally capitalize
  * Avoid technical terms
  * Everything should have a unique and relevant ID
  * Error events => Interrupting boundary error event

### Input Validation for CWP

  * Add a proper expression parser from ANTLRv4 for the FEEL language and make sure all expressions parse

### Input Validation for state

### Input Validation for Promela for activities (need to look at this more)
