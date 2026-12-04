from typing import Protocol, cast

from antlr4 import CommonTokenStream, InputStream, ParserRuleContext, ParseTreeWalker
from antlr4.error.ErrorStrategy import ParseCancellationException
from returns.result import Failure, Result, Success

from bpmncwpverify.antlr.FeelExprLexer import FeelExprLexer
from bpmncwpverify.antlr.FeelExprListener import FeelExprListener
from bpmncwpverify.antlr.FeelExprParser import FeelExprParser
from bpmncwpverify.core.error import (
    Error,
    ErrorException,
    ExpressionParseError,
    SourceLocation,
)
from bpmncwpverify.core.feel_tree import (
    AddNode,
    AndNode,
    BoolLiteralNode,
    ChooseNode,
    DivideNode,
    EqualNode,
    ExpressionNode,
    GENode,
    GTNode,
    IfNode,
    IntervalNode,
    LENode,
    ListNode,
    LTNode,
    MultiplyNode,
    NotEqualNode,
    NotNode,
    NumberLiteralNode,
    OrNode,
    PowerNode,
    QualifiedNameNode,
    SubtractNode,
    TripleListNode,
    TripleNode,
    XOrNode,
)
from bpmncwpverify.core.source_map import locate_parse_error
from bpmncwpverify.core.state import State, ThrowingErrorListener
from bpmncwpverify.visitors.feel_typechecker_visitor import TypeCheckerVisitor


class HasText(Protocol):
    def getText(self) -> str | None: ...


class Feel:
    __slots__ = ["ast"]

    def __init__(self, ast: ExpressionNode) -> None:
        self.ast = ast

    @classmethod
    def parse(cls, text: str) -> "Feel":
        lexer = FeelExprLexer(InputStream(text))
        lexer.removeErrorListeners()
        lexer.addErrorListener(ThrowingErrorListener())
        stream = CommonTokenStream(lexer)
        parser = FeelExprParser(stream)
        parser.removeErrorListeners()
        parser.addErrorListener(ThrowingErrorListener())

        try:
            tree = parser.compilation_unit()  # type: ignore
        except ParseCancellationException as exc:
            raise ErrorException(
                locate_parse_error(ExpressionParseError(str(exc)), exc)
            ) from exc

        listener = cls._Listener()
        ParseTreeWalker().walk(listener, tree)

        return cls(cast(ExpressionNode, listener.ast))

    def type_check(self, state: State) -> Result[str, Error]:
        typechecker = TypeCheckerVisitor(state)

        try:
            self.ast.accept(typechecker)
        except ErrorException as e:
            return Failure(e.error)

        return Success(typechecker.stack.pop())

    class _Listener(FeelExprListener):
        def __init__(self) -> None:
            super().__init__()
            self.stack: list[ExpressionNode] = []
            self.ast: ExpressionNode | None = None

        def _append_node(self, node: ExpressionNode, ctx: ParserRuleContext) -> None:
            assert ctx.start is not None
            node.location = SourceLocation(ctx.start.line, ctx.start.column + 1)
            self.stack.append(node)

        def exitCompilation_unit(
            self, ctx: FeelExprParser.Compilation_unitContext
        ) -> None:
            if len(self.stack) != 1:
                raise RuntimeError(
                    f"Expected one FEEL expression on the parser stack, found {len(self.stack)}"
                )
            self.ast = self.stack.pop()

        def exitNumberLiteral(self, ctx: FeelExprParser.NumberLiteralContext) -> None:
            self._append_node(NumberLiteralNode(ctx.getText()), ctx)

        def exitBoolLiteral(self, ctx: FeelExprParser.BoolLiteralContext) -> None:
            self._append_node(BoolLiteralNode(ctx.getText()), ctx)

        def exitQualifiedName(self, ctx: FeelExprParser.QualifiedNameContext) -> None:
            self._append_node(QualifiedNameNode(ctx.getText()), ctx)

        def exitAddExpression(self, ctx: FeelExprParser.AddExpressionContext) -> None:
            right = self.stack.pop()
            left = self.stack.pop()

            if ctx.ADD():  # type: ignore
                self._append_node(AddNode(left, right), ctx)
            else:
                self._append_node(SubtractNode(left, right), ctx)

        def exitMultExpression(self, ctx: FeelExprParser.MultExpressionContext) -> None:
            right = self.stack.pop()
            left = self.stack.pop()

            if ctx.MUL():  # type: ignore
                self._append_node(MultiplyNode(left, right), ctx)
            else:
                self._append_node(DivideNode(left, right), ctx)

        def exitPowExpression(self, ctx: FeelExprParser.PowExpressionContext) -> None:
            right = self.stack.pop()
            left = self.stack.pop()

            self._append_node(PowerNode(left, right), ctx)

        def exitSignedUnaryExpressionMinus(
            self, ctx: FeelExprParser.SignedUnaryExpressionMinusContext
        ) -> None:
            operand = self.stack.pop()
            if isinstance(operand, NumberLiteralNode):
                value = operand.value
                self._append_node(
                    NumberLiteralNode(
                        value[1:] if value.startswith("-") else "-" + value
                    ),
                    ctx,
                )
            else:
                assert ctx.start is not None
                zero = NumberLiteralNode("0")
                zero.location = SourceLocation(ctx.start.line, ctx.start.column + 1)
                self._append_node(SubtractNode(zero, operand), ctx)

        def exitCompExpression(self, ctx: FeelExprParser.CompExpressionContext) -> None:
            right = self.stack.pop()
            left = self.stack.pop()

            if ctx.LT():  # type: ignore
                self._append_node(LTNode(left, right), ctx)
            elif ctx.GT():  # type: ignore
                self._append_node(GTNode(left, right), ctx)
            elif ctx.LE():  # type: ignore
                self._append_node(LENode(left, right), ctx)
            elif ctx.GE():  # type: ignore
                self._append_node(GENode(left, right), ctx)
            elif ctx.EQUAL():  # type: ignore
                self._append_node(EqualNode(left, right), ctx)
            elif ctx.NOTEQUAL():  # type: ignore
                self._append_node(NotEqualNode(left, right), ctx)

        def exitCondAnd(self, ctx: FeelExprParser.CondAndContext) -> None:
            right = self.stack.pop()
            left = self.stack.pop()

            self._append_node(AndNode(left, right), ctx)

        def exitCondXOr(self, ctx: FeelExprParser.CondXOrContext) -> None:
            right = self.stack.pop()
            left = self.stack.pop()

            self._append_node(XOrNode(left, right), ctx)

        def exitCondOr(self, ctx: FeelExprParser.CondOrContext) -> None:
            right = self.stack.pop()
            left = self.stack.pop()

            self._append_node(OrNode(left, right), ctx)

        def exitPrimaryIfExpression(
            self, ctx: FeelExprParser.PrimaryIfExpressionContext
        ) -> None:
            elsedo = self.stack.pop()
            thendo = self.stack.pop()
            condition = self.stack.pop()

            self._append_node(IfNode(condition, thendo, elsedo), ctx)

        def exitFnInvocation(self, ctx: FeelExprParser.FnInvocationContext) -> None:
            argument = self.stack.pop()
            function = self.stack.pop()

            if isinstance(function, QualifiedNameNode) and function.name == "not":
                self._append_node(NotNode(argument), ctx)
            else:
                self.stack.append(function)
                self.stack.append(argument)

        def exitPrimaryList(self, ctx: FeelExprParser.PrimaryListContext) -> None:
            pass

        def exitList(self, ctx: FeelExprParser.ListContext) -> None:
            if ctx.expressionList() is None:  # type: ignore
                self._append_node(ListNode([]), ctx)

        def exitExpressionList(self, ctx: FeelExprParser.ExpressionListContext) -> None:
            expressions = ctx.getTypedRuleContexts(FeelExprParser.ExpressionContext)

            values: list[ExpressionNode] = []

            for _ in expressions:
                values.append(self.stack.pop())

            values.reverse()

            self._append_node(ListNode(values), ctx)

        def exitInterval(self, ctx: FeelExprParser.IntervalContext) -> None:
            upper = self.stack.pop()
            lower = self.stack.pop()

            opening = cast(HasText, ctx.getChild(0)).getText()
            closing = cast(HasText, ctx.getChild(ctx.getChildCount() - 1)).getText()

            self._append_node(
                IntervalNode(lower, upper, opening == "[", closing == "]"), ctx
            )

        def exitChooseExpression(
            self, ctx: FeelExprParser.ChooseExpressionContext
        ) -> None:
            contents = self.stack.pop()

            assert isinstance(contents, ListNode | IntervalNode)

            self._append_node(ChooseNode(contents), ctx)

        def exitTripExpression(self, ctx: FeelExprParser.TripExpressionContext) -> None:
            value = self.stack.pop()
            inputs = cast(ListNode, self.stack.pop())
            target = self.stack.pop()

            self._append_node(TripleNode(target, inputs, value), ctx)

        def exitTripleList(self, ctx: FeelExprParser.TripleListContext) -> None:
            triples = ctx.getTypedRuleContexts(FeelExprParser.TripleExpressionContext)

            values: list[TripleNode] = []

            for _ in triples:
                values.append(cast(TripleNode, self.stack.pop()))

            values.reverse()

            self._append_node(TripleListNode(values), ctx)
