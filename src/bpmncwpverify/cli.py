import argparse
import json
import logging
from collections.abc import Callable
from typing import TypeVar
from xml.etree.ElementTree import Element

import requests
from returns.functions import not_
from returns.io import IOFailure, IOResult, IOSuccess
from returns.pipeline import is_successful
from returns.result import Result
from returns.unsafe import unsafe_perform_io

from bpmncwpverify.core.bpmn import Bpmn
from bpmncwpverify.core.cbmc import (
    CbmcVerificationReport,
    verify_with_cbmc,
)
from bpmncwpverify.core.checking import Diagnostic, check_documents, check_sources
from bpmncwpverify.core.cwp import Cwp
from bpmncwpverify.core.error import (
    Error,
    HttpError,
    JsonDecodeError,
    LambdaVerificationError,
    RequestError,
    get_error_message,
)
from bpmncwpverify.core.frontends import bpmnParser
from bpmncwpverify.core.frontends.cwpMermaidParser import CwpMermaidParser
from bpmncwpverify.core.frontends.cwpXmlParser import CwpXmlParser
from bpmncwpverify.core.frontends.xml_source_map import XmlSourceMap
from bpmncwpverify.core.spin import (
    SpinVerificationReport,
    verify_with_spin,
)
from bpmncwpverify.core.state import State
from bpmncwpverify.util.file import (
    element_tree_from_string,
    read_file_as_string,
)

LAMBDA_URL = "https://iatjgvm4gt75bw4qwbz7l3bihq0irdns.lambda-url.us-east-1.on.aws/"

logging.basicConfig(level=logging.INFO)

_R = TypeVar("_R")


def _get_argument_parser(*, check_only: bool = False) -> "argparse.ArgumentParser":
    argument_parser = argparse.ArgumentParser(
        description=(
            "Check state, CWP, and BPMN inputs for parse and type errors"
            if check_only
            else "Verify the BPMN as a safe substitution for the CWP given the state"
        ),
        epilog=(
            "Without a state file, select models with --cwp and/or --bpmn."
            if check_only
            else None
        ),
    )

    argument_parser.add_argument(
        "state_file",
        nargs="?" if check_only else None,
        help="State definition text file (.txt or .mmd)",
    )
    argument_parser.add_argument(
        "cwp_file",
        nargs="?" if check_only else None,
        help="CWP state machine file in XML or MMD",
    )
    argument_parser.add_argument(
        "bpmn_file",
        nargs="?" if check_only else None,
        help="BPMN workflow file in XML",
    )
    if check_only:
        argument_parser.add_argument(
            "--cwp", dest="cwp_option", metavar="FILE", help="CWP Mermaid file to check"
        )
        argument_parser.add_argument(
            "--bpmn", dest="bpmn_option", metavar="FILE", help="BPMN XML file to check"
        )
        argument_parser.add_argument(
            "--json", action="store_true", help="Print document check results as JSON"
        )
        return argument_parser

    exclusive = argument_parser.add_mutually_exclusive_group()
    exclusive.add_argument(
        "--cloud",
        action="store_true",
        help="Run verification remotely on AWS Lambda",
    )
    exclusive.add_argument(
        "--cbmc",
        action="store_true",
        help="Run verification locally with CBMC",
    )
    return argument_parser


# ── Shared helpers ─────────────────────────────────────────────────────────────


def _element_tree_from_string(input: str, type: str) -> IOResult[Element, Error]:
    logging.info(f"    Converting {type} to XML tree")
    return element_tree_from_string(input)


def _verify_state(state_str: str) -> Result[State, Error]:
    logging.info("    Verifying state file")
    # Check if the state file is .mmd or .txt
    if _is_mermaid_state(state_str):
        return State.from_mmd_str(state_str)
    return State.from_str(state_str)


def _is_mermaid_cwp(cwp_str: str) -> bool:
    return cwp_str.lstrip().startswith("stateDiagram")


def _is_mermaid_state(state_str: str) -> bool:
    return state_str.lstrip().startswith("classDiagram")


def _parse_cwp_file(cwp_str: str) -> IOResult[Element | str, Error]:
    if _is_mermaid_cwp(cwp_str):
        logging.info("    Identified CWP as Mermaid format")
        return IOSuccess(cwp_str)

    return _element_tree_from_string(cwp_str, "CWP")


def _verify_cwp_with_state(
    cwp_parsed: Element | str, state: State
) -> IOResult[Cwp, Error]:
    logging.info("    Verifying CWP against state")
    if isinstance(cwp_parsed, str):
        return IOResult.from_result(CwpMermaidParser.from_mmd(cwp_parsed, state))

    return IOResult.from_result(CwpXmlParser.from_xml(cwp_parsed, state))


def _verify_bpmn_with_state(
    bpmn_xml: Element, state: State, sources: XmlSourceMap | None = None
) -> IOResult[Bpmn, Error]:
    logging.info("    Verifying BPMN against state")
    return IOResult.from_result(bpmnParser.from_xml(bpmn_xml, state, sources))


def _verify_inputs(
    state_str: str,
    cwp_parsed: Element | str,
    bpmn_xml: Element,
    verify_fn: Callable[[State, Cwp, Bpmn], IOResult[_R, Error]],
    bpmn_sources: XmlSourceMap | None = None,
) -> IOResult[_R, Error]:
    logging.info("Verifying state and comparing against CWP and BPMN files 0/3")
    return IOResult.from_result(_verify_state(state_str)).bind(  # pyright: ignore[reportUnknownMemberType]
        lambda state: _verify_cwp_with_state(cwp_parsed, state).bind(  # pyright: ignore[reportUnknownMemberType]
            lambda cwp: _verify_bpmn_with_state(bpmn_xml, state, bpmn_sources).bind(  # pyright: ignore[reportUnknownMemberType]
                lambda bpmn: verify_fn(state, cwp, bpmn)
            )
        )
    )


def _read_inputs(
    state_file: str,
    cwp_file: str,
    bpmn_file: str,
    next_fn: Callable[[str, str, str], IOResult[_R, Error]],
) -> IOResult[_R, Error]:
    logging.info("Reading input files 0/3")

    def _read(path: str) -> IOResult[str, Error]:
        logging.info(f"    Reading file: {path}")
        return read_file_as_string(path)

    return _read(state_file).bind(  # pyright: ignore[reportUnknownMemberType]
        lambda state: _read(cwp_file).bind(  # pyright: ignore[reportUnknownMemberType]
            lambda cwp: _read(bpmn_file).bind(  # pyright: ignore[reportUnknownMemberType]
                lambda bpmn: next_fn(state, cwp, bpmn)
            )
        )
    )


def _print_result(result: IOResult[_R, Error], format_fn: Callable[[_R], str]) -> int:
    if not_(is_successful)(result):
        print(get_error_message(unsafe_perform_io(result.failure())))
        return 1
    print(format_fn(unsafe_perform_io(result.unwrap())))
    return 0


# ── Verification entry points ──────────────────────────────────────────────────


def _trigger_lambda(
    state: str, cwp: str, bpmn: str
) -> IOResult[SpinVerificationReport, Error]:
    try:
        response: requests.Response = requests.post(
            url=LAMBDA_URL,
            json={
                "state": state,
                "cwp": cwp,
                "bpmn": bpmn,
            },
        )
        response.raise_for_status()
        report = response.json(object_hook=lambda obj: SpinVerificationReport(**obj))
        return IOSuccess(report)
    except requests.exceptions.HTTPError as err:
        if err.response.status_code == 400:
            return IOFailure(LambdaVerificationError(err.response.text))
        else:
            return IOFailure(
                HttpError(
                    err.response.status_code, err.response.reason, err.response.text
                )
            )
    except requests.exceptions.JSONDecodeError as err:
        return IOFailure(JsonDecodeError(err.response.text if err.response else ""))
    except requests.exceptions.RequestException as err:
        return IOFailure(RequestError(err))


def _verify_on_lambda_from_files(
    state_file: str, cwp_file: str, bpmn_file: str
) -> IOResult[SpinVerificationReport, Error]:
    return _read_inputs(state_file, cwp_file, bpmn_file, _trigger_lambda)


def _verify_with_cbmc_from_files(
    state_file: str, cwp_file: str, bpmn_file: str
) -> IOResult[CbmcVerificationReport, Error]:
    return _read_inputs(
        state_file,
        cwp_file,
        bpmn_file,
        lambda state, cwp_str, bpmn_str: _parse_cwp_file(cwp_str).bind(  # pyright: ignore[reportUnknownMemberType]
            lambda cwp_parsed: _element_tree_from_string(bpmn_str, "BPMN").bind(  # pyright: ignore[reportUnknownMemberType]
                lambda bpmn_xml: _verify_inputs(
                    state,
                    cwp_parsed,
                    bpmn_xml,
                    _log_and_verify_with_cbmc,
                    bpmn_sources=XmlSourceMap(bpmn_str, bpmn_xml),
                )
            )
        ),
    )


def _log_and_verify_with_cbmc(
    s: State, c: Cwp, b: Bpmn
) -> IOResult[CbmcVerificationReport, Error]:
    logging.info("Running CBMC verification on files....")
    return verify_with_cbmc(s, c, b)


def _log_and_verify_with_spin(
    s: State, c: Cwp, b: Bpmn
) -> IOResult[SpinVerificationReport, Error]:
    logging.info("Generating Promela from state, CWP, and BPMN")
    logging.info("Running Spin verification on generated Promela...")
    return verify_with_spin(s, c, b)


# cli_verify exposes the Spin path for tests and external callers.
# May be a candidate for removal once the public API is clarified.
def cli_verify(
    state_file: str, cwp_file: str, bpmn_file: str
) -> IOResult[SpinVerificationReport, Error]:
    return _read_inputs(state_file, cwp_file, bpmn_file, web_verify)


def verify() -> int:
    argument_parser = _get_argument_parser()
    args = argument_parser.parse_args()

    if args.cloud:
        return _print_result(
            _verify_on_lambda_from_files(
                args.state_file, args.cwp_file, args.bpmn_file
            ),
            lambda r: r.spin_report,
        )
    elif args.cbmc:
        return _print_result(
            _verify_with_cbmc_from_files(
                args.state_file, args.cwp_file, args.bpmn_file
            ),
            lambda r: (
                f"CBMC VERIFICATION SUCCESSFUL\n"
                f"  Workflow:    {args.bpmn_file}\n"
                f"  C file:      {r.file_path}\n"
                f"  BOUND:       {r.bound}  (--unwind {r.bound + 1})\n"
                f"  Properties:  P1-P3 passed (correctness)\n"
                f"               P4 passed ({r.reachability_output.count(': SATISFIED')} CWP states reachable)"
            ),
        )
    else:
        return _print_result(
            cli_verify(args.state_file, args.cwp_file, args.bpmn_file),
            lambda r: r.spin_report,
        )


def web_verify(
    state: str, cwp_str: str, bpmn_str: str
) -> IOResult[SpinVerificationReport, Error]:
    logging.info("Converting CWP and BPMN files to trees 0/2")
    return _parse_cwp_file(cwp_str).bind(  # pyright: ignore[reportUnknownMemberType]
        lambda cwp_parsed: _element_tree_from_string(bpmn_str, "BPMN").bind(  # pyright: ignore[reportUnknownMemberType]
            lambda bpmn_xml: _verify_inputs(
                state,
                cwp_parsed,
                bpmn_xml,
                _log_and_verify_with_spin,
                bpmn_sources=XmlSourceMap(bpmn_str, bpmn_xml),
            )
        )
    )


def check() -> int:
    argument_parser = _get_argument_parser(check_only=True)
    args = argument_parser.parse_args()

    if args.cwp_option is not None:
        if args.cwp_file is not None:
            argument_parser.error("provide CWP either positionally or with --cwp")
        args.cwp_file = args.cwp_option
    if args.bpmn_option is not None:
        if args.bpmn_file is not None:
            argument_parser.error("provide BPMN either positionally or with --bpmn")
        args.bpmn_file = args.bpmn_option

    if all(path is None for path in (args.state_file, args.cwp_file, args.bpmn_file)):
        argument_parser.error("provide at least one state, CWP, or BPMN file")

    try:
        return _run_check(args)
    except BrokenPipeError:
        return 1
    except Exception as exc:
        diagnostic = Diagnostic.internal_error("check", exc)
        if args.json:
            print(json.dumps({"documents": check_documents({"check": diagnostic})}))
        else:
            print(f"check: {diagnostic.error_class}: {diagnostic.error_message}")
        return 1


def _run_check(args: argparse.Namespace) -> int:
    source_paths = {
        "state": args.state_file,
        "cwp": args.cwp_file,
        "bpmn": args.bpmn_file,
    }
    sources: dict[str, str] = {}
    file_errors: dict[str, Diagnostic] = {}
    for source, path in source_paths.items():
        if path is None:
            continue
        result = read_file_as_string(path, newline="" if args.json else None)
        if not is_successful(result):
            error = unsafe_perform_io(result.failure())
            if args.json:
                file_errors[source] = Diagnostic.from_error(source, error)
                continue
            print(get_error_message(error))
            return 1
        sources[source] = unsafe_perform_io(result.unwrap())

    if args.json:
        documents = check_documents({**sources, **file_errors})
        print(json.dumps({"documents": documents}))
        return int(any(document["diagnostics"] for document in documents.values()))

    diagnostics = check_sources(
        state_source=sources.get("state"),
        cwp_source=sources.get("cwp"),
        bpmn_source=sources.get("bpmn"),
    )
    for diagnostic in diagnostics:
        path = source_paths[diagnostic.source]
        position = ""
        if diagnostic.line is not None and diagnostic.col is not None:
            position = f":{diagnostic.line}:{diagnostic.col}"
        print(
            f"{path}{position}: "
            f"{diagnostic.error_class}: \n\t{diagnostic.error_message}"
        )

    if diagnostics:
        return 1
    elif args.state_file is None:
        print(
            "No syntax errors found. "
            "State-dependent checks skipped (no state file provided)."
        )
        return 0
    else:
        print("No errors found.")
        return 0
