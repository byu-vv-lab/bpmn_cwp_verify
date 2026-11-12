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
    CwpSyntaxError,
    Error,
    ErrorException,
    FileXmlParseError,
    get_error_message,
)
from bpmncwpverify.core.feel import Feel
from bpmncwpverify.core.frontends.bpmnParser import from_xml
from bpmncwpverify.core.frontends.cwpMermaidParser import CwpMermaidParser
from bpmncwpverify.core.state import State


class Diagnostic:
    def __init__(
        self,
        source: str,
        error_class: str,
        error_message: str,
        line: int = 0,
        col: int = 0,
    ):
        self.source = source
        self.error_class = error_class
        self.error_message = error_message
        self.line = line
        self.col = col

    @classmethod
    def from_error(cls, source: str, error: Error) -> "Diagnostic":
        error_class = error.__class__.__name__
        error_message = get_error_message(error)
        location = error.location

        return cls(
            source,
            error_class,
            error_message,
            line=location.line if location else 0,
            col=location.column if location else 0,
        )


def _check_cwp_feel_syntax(
    tree: CwpParser.DiagramContext,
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
            try:
                Feel.parse(expression)
            except ErrorException as exc:
                diagnostics.append(Diagnostic.from_error("cwp", exc.error))

    ParseTreeWalker().walk(SyntaxListener(), tree)
    return diagnostics


def _check_bpmn_feel_syntax(root: Element) -> list[Diagnostic]:
    diagnostics: list[Diagnostic] = []
    for process in root.findall("bpmn:process", BPMN_XML_NAMESPACE):
        if process.get("processType", "Private") == "Public":
            continue

        for element in process:
            texts: list[str | None] = []
            if element.tag == f"{{{BPMN_XML_NAMESPACE['bpmn']}}}sequenceFlow":
                texts.append(element.get("name"))
                condition = element.find("bpmn:conditionExpression", BPMN_XML_NAMESPACE)
                if condition is not None:
                    texts.append(condition.text)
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
                        texts.append(behavior.text)

            for text in texts:
                if text:
                    try:
                        Feel.parse(text)
                    except ErrorException as exc:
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
                    Diagnostic.from_error("cwp", CwpSyntaxError(str(exc)))
                )
            else:
                source_errors.extend(_check_cwp_feel_syntax(tree))
        else:
            result = CwpMermaidParser.from_mmd(cwp_source, cur_state)
            if not is_successful(result):
                source_errors.append(Diagnostic.from_error("cwp", result.failure()))

    if bpmn_source is not None:
        try:
            root = ElementTree.fromstring(bpmn_source)
        except (ParseError, DefusedXmlException) as exc:
            source_errors.append(
                Diagnostic.from_error("bpmn", FileXmlParseError(str(exc)))
            )
        else:
            if cur_state is None:
                source_errors.extend(_check_bpmn_feel_syntax(root))

            else:
                try:
                    bpmn_result: Result[Bpmn, Error] = from_xml(root, cur_state)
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
