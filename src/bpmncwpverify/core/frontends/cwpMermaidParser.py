from typing import Any, cast

from antlr4 import CommonTokenStream, InputStream, ParseTreeWalker
from antlr4.error.ErrorStrategy import ParseCancellationException
from returns.functions import not_
from returns.pipeline import is_successful
from returns.result import Failure, Result, Success

from bpmncwpverify.antlr.CwpLexer import CwpLexer
from bpmncwpverify.antlr.CwpListener import CwpListener
from bpmncwpverify.antlr.CwpParser import CwpParser
from bpmncwpverify.builder.cwp_builder import CwpBuilder
from bpmncwpverify.core.cwp import Cwp, CwpEdge, CwpState
from bpmncwpverify.core.error import CwpSyntaxError, Error, ErrorException
from bpmncwpverify.core.state import State, ThrowingErrorListener


class CwpMermaidParser:
    class _BuilderListener(CwpListener):
        def __init__(self, builder: "CwpBuilder", state: State):
            self.builder = builder
            self.state = state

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
                raw_expr: str = expr_clause_node.getText()
                raw_expr_text: str = self._extract_expr_text(raw_expr)
                expr: str = CwpEdge.cleanup_expression(raw_expr_text)
                edge.expression = CwpEdge.build_ast(expr)

                result = edge.parse_initial_values().bind(self._apply_initial_values)  # pyright: ignore[reportUnknownMemberType]
                if not_(is_successful)(result):
                    raise ErrorException(result.failure())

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
                raw_expr: str = expr_clause_node.getText()
                raw_expr_text: str = self._extract_expr_text(raw_expr)
                expr: str = CwpEdge.cleanup_expression(raw_expr_text)
                edge.expression = CwpEdge.build_ast(expr)

                result = edge.expression.type_check(self.state)
                if not_(is_successful)(result):
                    raise ErrorException(result.failure())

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
    def from_mmd(mmd_str: str, state: State) -> Result["Cwp", Error]:
        listener = CwpMermaidParser._BuilderListener(CwpBuilder(), state)

        try:
            tree = CwpMermaidParser.parse_tree(mmd_str)
            ParseTreeWalker().walk(listener, tree)
        except ParseCancellationException as e:
            return Failure(CwpSyntaxError(str(e)))
        except ErrorException as e:
            assert e.args, "Error does not have enough arguments"
            return Failure(e.error)

        result: Result[Cwp, Error] = listener.builder.build()
        return result
