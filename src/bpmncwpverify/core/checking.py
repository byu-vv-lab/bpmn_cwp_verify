import re
from collections.abc import Generator, Mapping
from contextlib import contextmanager
from typing import Any, TypedDict, cast
from xml.etree.ElementTree import Element, ParseError

from antlr4 import ParseTreeWalker
from antlr4.error.ErrorStrategy import ParseCancellationException
from antlr4.tree.Tree import TerminalNode
from defusedxml import ElementTree
from defusedxml.common import DefusedXmlException
from returns.pipeline import is_successful
from returns.result import Result

from bpmncwpverify.antlr.CwpListener import CwpListener
from bpmncwpverify.antlr.CwpParser import CwpParser
from bpmncwpverify.core.bpmn import BPMN_XML_NAMESPACE, Bpmn, Task, get_element_type
from bpmncwpverify.core.cwp import CwpEdge
from bpmncwpverify.core.error import (
    BpmnStructureError,
    CwpSyntaxError,
    Error,
    ErrorException,
    ExpressionParseError,
    FileXmlParseError,
    StateSyntaxError,
    get_error_location,
    get_error_message,
)
from bpmncwpverify.core.feel import Feel
from bpmncwpverify.core.frontends.bpmnParser import from_xml
from bpmncwpverify.core.frontends.cwpMermaidParser import CwpMermaidParser
from bpmncwpverify.core.frontends.xml_source_map import XmlSourceMap
from bpmncwpverify.core.source_map import ExpressionSource, locate_parse_error
from bpmncwpverify.core.state import State


class Diagnostic:
    def __init__(
        self,
        source: str,
        error_class: str,
        error_message: str,
        line: int | None = None,
        col: int | None = None,
        *,
        length: int = 0,
        syntax_error: bool = False,
    ):
        self.source = source
        self.error_class = error_class
        self.error_message = error_message
        self.line = line
        self.col = col
        self.length = length
        self.syntax_error = syntax_error

    def to_dict(self) -> dict[str, str | int | None]:
        return {
            "source": self.source,
            "error_class": self.error_class,
            "error_message": self.error_message,
            "line": self.line,
            "col": self.col,
        }

    @classmethod
    def from_error(
        cls, source: str, error: Error, *, syntax_error: bool = False
    ) -> "Diagnostic":
        error_class = error.__class__.__name__
        error_message = get_error_message(error)
        location = get_error_location(error)
        return cls(
            source,
            error_class,
            error_message,
            line=location.line if location else None,
            col=location.column if location else None,
            length=location.length if location else 0,
            syntax_error=syntax_error
            or isinstance(
                error,
                StateSyntaxError
                | CwpSyntaxError
                | ExpressionParseError
                | FileXmlParseError,
            ),
        )

    @classmethod
    def internal_error(cls, source: str, exc: Exception) -> "Diagnostic":
        return cls(
            source,
            "InternalCheckError",
            f"The checker could not finish ({type(exc).__name__}).",
        )


@contextmanager
def _collect_check_errors(
    source: str, diagnostics: list[Diagnostic]
) -> Generator[None, None, None]:
    try:
        yield
    except ErrorException as exc:
        diagnostics.append(Diagnostic.from_error(source, exc.error))
    except Exception as exc:
        diagnostics.append(Diagnostic.internal_error(source, exc))


def _check_cwp_feel_syntax(
    tree: CwpParser.DiagramContext,
    source: str,
) -> list[Diagnostic]:
    diagnostics: list[Diagnostic] = []

    class SyntaxListener(CwpListener):
        def visitTerminal(self, node: TerminalNode) -> None:
            symbol = cast(Any, node).getSymbol()
            if symbol.type != CwpParser.EXPR_CLAUSE:
                return

            expression = CwpEdge.cleanup_expression(
                cast(Any, node).getText()[1:].strip()
            )
            start = symbol.start + 1
            mapped = ExpressionSource.from_slice(
                source, start, symbol.stop + 1
            ).with_cleaned_text(expression)
            try:
                Feel.parse(expression)
            except ErrorException as exc:
                mapped.remap_error(exc.error)
                diagnostics.append(Diagnostic.from_error("cwp", exc.error))

    ParseTreeWalker().walk(SyntaxListener(), tree)
    return diagnostics


def _check_bpmn_feel_syntax(
    root: Element, sources: XmlSourceMap, diagnostics: list[Diagnostic]
) -> None:
    for process in root.findall("bpmn:process", BPMN_XML_NAMESPACE):
        if process.get("processType", "Private") == "Public":
            continue

        for element in process:
            texts: list[ExpressionSource] = []
            if element.tag == f"{{{BPMN_XML_NAMESPACE['bpmn']}}}sequenceFlow":
                try:
                    mapped = sources.attribute(element, "name")
                except ErrorException as exc:
                    diagnostics.append(Diagnostic.from_error("bpmn", exc.error))
                    continue
                texts.append(mapped)
            else:
                element_type = get_element_type(element.tag.partition("}")[2])
                if is_successful(element_type) and issubclass(
                    element_type.unwrap(), Task
                ):
                    behavior = element.find("nullpromela_code")
                    if behavior is None:
                        behavior = element.find(
                            "bpmn:documentation", BPMN_XML_NAMESPACE
                        )
                    if behavior is not None:
                        texts.append(sources.text(behavior))

            for mapped in texts:
                if mapped.text:
                    try:
                        Feel.parse(mapped.text)
                    except ErrorException as exc:
                        mapped.remap_error(exc.error)
                        diagnostics.append(Diagnostic.from_error("bpmn", exc.error))


def check_sources(
    state_source: str | None = None,
    cwp_source: str | None = None,
    bpmn_source: str | None = None,
) -> list[Diagnostic]:
    source_errors: list[Diagnostic] = []
    cur_state: State | None = None

    if state_source is not None:
        with _collect_check_errors("state", source_errors):
            state_errors: list[Error] = []
            state_result = State.from_mmd_str(state_source, errors=state_errors)
            if is_successful(state_result):
                cur_state = state_result.unwrap()
            else:
                source_errors.extend(
                    Diagnostic.from_error("state", error)
                    for error in (state_errors or [state_result.failure()])
                )

    if cwp_source is not None:
        with _collect_check_errors("cwp", source_errors):
            if cur_state is None:
                try:
                    tree = CwpMermaidParser.parse_tree(cwp_source)
                except ParseCancellationException as exc:
                    source_errors.append(
                        Diagnostic.from_error(
                            "cwp", locate_parse_error(CwpSyntaxError(str(exc)), exc)
                        )
                    )
                else:
                    source_errors.extend(_check_cwp_feel_syntax(tree, cwp_source))
            else:
                cwp_errors: list[Error] = []
                result = CwpMermaidParser.from_mmd(
                    cwp_source, cur_state, errors=cwp_errors
                )
                if not is_successful(result):
                    source_errors.extend(
                        Diagnostic.from_error("cwp", error)
                        for error in (cwp_errors or [result.failure()])
                    )

    if bpmn_source is not None:
        with _collect_check_errors("bpmn", source_errors):
            try:
                root = ElementTree.fromstring(bpmn_source)
            except (ParseError, DefusedXmlException) as exc:
                error = FileXmlParseError.from_exception(exc)
                source_errors.append(Diagnostic.from_error("bpmn", error))
            else:
                sources = XmlSourceMap(bpmn_source, root)
                if root.tag != f"{{{BPMN_XML_NAMESPACE['bpmn']}}}definitions":
                    root_error = BpmnStructureError(
                        root.tag, "Expected a BPMN definitions root element"
                    )
                    root_error.location = sources.location(root)
                    source_errors.append(
                        Diagnostic.from_error("bpmn", root_error, syntax_error=True)
                    )
                    return source_errors

                if cur_state is None:
                    _check_bpmn_feel_syntax(root, sources, source_errors)
                else:
                    bpmn_errors: list[Error] = []
                    try:
                        bpmn_result: Result[Bpmn, Error] = from_xml(
                            root, cur_state, sources, errors=bpmn_errors
                        )
                        if not bpmn_errors and not is_successful(bpmn_result):
                            bpmn_errors.append(bpmn_result.failure())
                    finally:
                        source_errors.extend(
                            Diagnostic.from_error("bpmn", error)
                            for error in bpmn_errors
                        )

    return source_errors


class EditorDiagnostic(TypedDict):
    code: str
    message: str
    range: dict[str, int] | None


class DocumentCheck(TypedDict):
    syntax: str
    typecheck: str
    skipReason: str | None
    diagnostics: list[EditorDiagnostic]


def _editor_diagnostics(text: str, errors: list[Diagnostic]) -> list[EditorDiagnostic]:
    starts = [0] + [match.end() for match in re.finditer(r"\r\n?|\n", text)]
    diagnostics: list[EditorDiagnostic] = []
    for error in errors:
        span = None
        if (
            error.line is not None
            and error.col is not None
            and error.line <= len(starts)
        ):
            start = starts[error.line - 1] + error.col - 1
            end = start + error.length
            if 0 <= start <= end <= len(text):
                offset = len(text[:start].encode("utf-16-le", "surrogatepass")) // 2
                length = len(text[start:end].encode("utf-16-le", "surrogatepass")) // 2
                span = {"start": offset, "end": offset + length}
        diagnostics.append(
            {"code": error.error_class, "message": error.error_message, "range": span}
        )
    return diagnostics


def check_documents(
    sources: Mapping[str, str | Diagnostic],
) -> dict[str, DocumentCheck]:
    """Report the outcome for each input, including files that could not be read."""
    # Normalize lone CRs for the parsers while keeping original character offsets.
    texts = {
        source: re.sub(r"\r(?!\n)", "\n", text)
        for source, text in sources.items()
        if isinstance(text, str)
    }
    errors = (
        check_sources(texts.get("state"), texts.get("cwp"), texts.get("bpmn"))
        if texts
        else []
    )
    state_skip = None
    if "state" not in sources:
        state_skip = "missing_state"
    elif "state" not in texts or any(error.source == "state" for error in errors):
        state_skip = "invalid_state"

    documents: dict[str, DocumentCheck] = {}
    for source, text in sources.items():
        source_errors = (
            [text]
            if isinstance(text, Diagnostic)
            else [error for error in errors if error.source == source]
        )
        syntax = "passed"
        if isinstance(text, Diagnostic) or any(
            error.error_class == "InternalCheckError" for error in source_errors
        ):
            syntax = "incomplete"
        elif any(error.syntax_error for error in source_errors):
            syntax = "failed"

        skip_reason = state_skip if source in texts and source != "state" else None
        if skip_reason:
            typecheck = "skipped"
        elif syntax != "passed":
            typecheck = "incomplete"
        else:
            typecheck = "failed" if source_errors else "passed"

        documents[source] = {
            "syntax": syntax,
            "typecheck": typecheck,
            "skipReason": skip_reason,
            "diagnostics": _editor_diagnostics(texts.get(source, ""), source_errors)
            if source_errors
            else [],
        }
    return documents
