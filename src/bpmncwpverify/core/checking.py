from typing import Any, cast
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
    FileXmlParseError,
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
    ):
        self.source = source
        self.error_class = error_class
        self.error_message = error_message
        self.line = line
        self.col = col

    def to_dict(self) -> dict[str, str | int | None]:
        return {
            "source": self.source,
            "error_class": self.error_class,
            "error_message": self.error_message,
            "line": self.line,
            "col": self.col,
        }

    @classmethod
    def from_error(cls, source: str, error: Error) -> "Diagnostic":
        error_class = error.__class__.__name__
        error_message = get_error_message(error)
        location = get_error_location(error)
        return cls(
            source,
            error_class,
            error_message,
            line=location.line if location else None,
            col=location.column if location else None,
        )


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


def _check_bpmn_feel_syntax(root: Element, sources: XmlSourceMap) -> list[Diagnostic]:
    diagnostics: list[Diagnostic] = []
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

    return diagnostics


def check_sources(
    state_source: str | None = None,
    cwp_source: str | None = None,
    bpmn_source: str | None = None,
) -> list[Diagnostic]:
    source_errors: list[Diagnostic] = []
    cur_state: State | None = None

    if state_source is not None:
        state_result: Result[State, Error] = State.from_mmd_str(state_def=state_source)
        if is_successful(state_result):
            cur_state = state_result.unwrap()
        else:
            state_error: Error = state_result.failure()
            state_diagnostic = Diagnostic.from_error("state", state_error)
            source_errors.append(state_diagnostic)

    if cwp_source is not None:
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
            result = CwpMermaidParser.from_mmd(cwp_source, cur_state)
            if not is_successful(result):
                source_errors.append(Diagnostic.from_error("cwp", result.failure()))

    if bpmn_source is not None:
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
                source_errors.append(Diagnostic.from_error("bpmn", root_error))
                return source_errors

            if cur_state is None:
                source_errors.extend(_check_bpmn_feel_syntax(root, sources))

            else:
                try:
                    bpmn_result: Result[Bpmn, Error] = from_xml(
                        root, cur_state, sources
                    )
                except ErrorException as exc:
                    source_errors.append(Diagnostic.from_error("bpmn", exc.error))
                else:
                    if not is_successful(bpmn_result):
                        bpmn_error: Error = bpmn_result.failure()
                        bpmn_diagnostic: Diagnostic = Diagnostic.from_error(
                            "bpmn", bpmn_error
                        )
                        source_errors.append(bpmn_diagnostic)

    return source_errors
