from typing import Any, cast

from antlr4 import CommonTokenStream, InputStream, ParseTreeWalker
from antlr4.error.ErrorStrategy import ParseCancellationException
from antlr4.tree.Tree import ParseTreeListener, RuleNode
from returns.functions import not_
from returns.pipeline import is_successful
from returns.result import Failure, Result, Success

from bpmncwpverify.antlr.CwpLexer import CwpLexer
from bpmncwpverify.antlr.CwpListener import CwpListener
from bpmncwpverify.antlr.CwpParser import CwpParser
from bpmncwpverify.builder.cwp_builder import CwpBuilder
from bpmncwpverify.core.cwp import Cwp, CwpEdge, CwpState
from bpmncwpverify.core.error import (
    CwpSyntaxError,
    Error,
    ErrorException,
    FlowExpressionError,
)
from bpmncwpverify.core.feel import Feel
from bpmncwpverify.core.source_map import ExpressionSource, locate_parse_error
from bpmncwpverify.core.state import State, ThrowingErrorListener
from bpmncwpverify.core.typechecking import BOOL


class CwpMermaidParser:
    class _CheckingWalker(ParseTreeWalker):  # type: ignore[misc]
        def __init__(self, errors: list[Error]) -> None:
            self.errors = errors

        def exitRule(self, listener: ParseTreeListener, r: RuleNode) -> None:
            try:
                super().exitRule(listener, r)
            except ErrorException as exc:
                self.errors.append(exc.error)

    class _BuilderListener(CwpListener):
        def __init__(
            self, builder: "CwpBuilder", state: State, source: str | None = None
        ):
            self.builder = builder
            self.state = state
            self.source = source

        def _parse_expression(
            self, clause: Any
        ) -> tuple[Feel, ExpressionSource | None]:
            raw = clause.getText()
            expression = CwpEdge.cleanup_expression(self._extract_expr_text(raw))
            mapped = None
            if self.source is not None:
                start = clause.getSymbol().start + 1
                mapped = ExpressionSource.from_slice(
                    self.source, start, start + len(raw) - 1
                ).with_cleaned_text(expression)
            try:
                return CwpEdge.build_ast(expression), mapped
            except ErrorException as exc:
                if mapped is not None:
                    mapped.remap_error(exc.error)
                raise

        def exitStartTransition(self, ctx: CwpParser.StartTransitionContext) -> None:
            target_node = cast(Any, ctx).ID()

            assert target_node is not None

            target_id: str = target_node.getText()

            edge = CwpEdge.from_mmd(
                target_id,
                self.builder.gen_edge_name(),
            )

            expr_clause_node = cast(Any, ctx).EXPR_CLAUSE()
            if expr_clause_node is not None:
                edge.expression, mapped = self._parse_expression(expr_clause_node)

                result = edge.parse_initial_values().bind(self._apply_initial_values)  # pyright: ignore[reportUnknownMemberType]
                if not_(is_successful)(result):
                    error = result.failure()
                    if mapped is not None:
                        if error.location is None:
                            error.location = edge.expression.ast.location
                        mapped.remap_error(error)
                    raise ErrorException(error)

            all_variables_assigned = self.state.assert_all_values_set()
            if not is_successful(all_variables_assigned):
                raise ErrorException(all_variables_assigned.failure())

            self.builder = self.builder.with_start_edge(
                edge,
            )

        def exitStateDecl(self, ctx: CwpParser.StateDeclContext) -> None:
            string_node = cast(Any, ctx).STRING()
            id_node = cast(Any, ctx).ID()

            assert string_node is not None, "STRING is required by grammar"
            assert id_node is not None, "ID is required by grammar"

            display_name: str = string_node.getText().strip('"')
            state_id: str = id_node.getText()

            state = CwpState.from_mmd(state_id, display_name)
            self.builder = self.builder.with_state(state)

        def exitEdgeTransition(self, ctx: CwpParser.EdgeTransitionContext) -> None:
            source_node = cast(Any, ctx).ID(0)
            target_node = cast(Any, ctx).ID(1)

            assert source_node is not None and target_node is not None

            source_id: str = source_node.getText()
            target_id: str = target_node.getText()

            edge = CwpEdge.from_mmd(
                target_id,
                self.builder.gen_edge_name(),
            )

            expr_clause_node = cast(Any, ctx).EXPR_CLAUSE()
            if expr_clause_node is not None:
                edge.expression, mapped = self._parse_expression(expr_clause_node)

                result = edge.expression.type_check(self.state)
                if not_(is_successful)(result):
                    error = result.failure()
                    if mapped is not None:
                        mapped.remap_error(error)
                    raise ErrorException(error)

                if result.unwrap() != BOOL:
                    expression = CwpEdge.cleanup_expression(
                        self._extract_expr_text(expr_clause_node.getText())
                    )
                    error = FlowExpressionError(
                        edge.id,
                        expression,
                        "Transition guard must evaluate to a bool",
                    )
                    error.location = edge.expression.ast.location
                    if mapped is not None:
                        mapped.remap_error(error)
                    raise ErrorException(error)

            self.builder = self.builder.with_edge(
                edge,
                source_id,
                target_id,
            )

        def _extract_expr_text(self, raw: str) -> str:
            return raw[1:].strip()

        def _apply_initial_values(
            self, initial_values: list[tuple[str, str | list[str]]]
        ) -> Result[None, Error]:
            for name, value in initial_values:
                if isinstance(value, list):
                    result = self.state.set_array_value(name, value)
                else:
                    if self.state.name_is_var(name):
                        result = self.state.set_variable_value(name, value)
                    else:
                        result = self.state.set_const_value(name, value)
                if not is_successful(result):
                    return Failure(result.failure())
            return Success(None)

    @staticmethod
    def parse_tree(mmd_str: str) -> CwpParser.DiagramContext:
        lexer = CwpLexer(InputStream(mmd_str))
        lexer.removeErrorListeners()
        lexer.addErrorListener(ThrowingErrorListener())
        token_stream = CommonTokenStream(lexer)
        parser = CwpParser(token_stream)
        parser.removeErrorListeners()
        parser.addErrorListener(ThrowingErrorListener())

        return cast(CwpParser.DiagramContext, cast(Any, parser).diagram())

    @staticmethod
    def from_mmd(
        mmd_str: str, state: State, *, errors: list[Error] | None = None
    ) -> Result["Cwp", Error]:
        listener = CwpMermaidParser._BuilderListener(CwpBuilder(), state, mmd_str)
        first_error = len(errors) if errors is not None else 0

        try:
            tree = CwpMermaidParser.parse_tree(mmd_str)
            walker = (
                ParseTreeWalker()
                if errors is None
                else CwpMermaidParser._CheckingWalker(errors)
            )
            walker.walk(listener, tree)
        except ParseCancellationException as e:
            return Failure(locate_parse_error(CwpSyntaxError(str(e)), e))
        except ErrorException as e:
            assert e.args, "Error does not have enough arguments"
            return Failure(e.error)

        if errors is not None and len(errors) > first_error:
            return Failure(errors[first_error])
        return listener.builder.build()
