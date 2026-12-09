from returns.maybe import Maybe, Nothing

from bpmncwpverify.core.error import SourceLocation


class ExpressionNode:
    location: SourceLocation | None = None

    def accept(self, visitor: "FeelVisitor") -> None:
        pass


class NumberLiteralNode(ExpressionNode):
    __slots__ = ["value"]

    def __init__(self, value: str):
        self.value = value

    def accept(self, visitor: "FeelVisitor") -> None:
        visitor.visit_number_literal(self)
        visitor.end_visit_number_literal(self)


class BoolLiteralNode(ExpressionNode):
    __slots__ = ["value"]

    def __init__(self, value: str):
        self.value = value

    def accept(self, visitor: "FeelVisitor") -> None:
        visitor.visit_bool_literal(self)
        visitor.end_visit_bool_literal(self)


class QualifiedNameNode(ExpressionNode):
    __slots__ = ["name"]

    def __init__(self, name: str):
        self.name = name

    def accept(self, visitor: "FeelVisitor") -> None:
        visitor.visit_qualified_name(self)
        visitor.end_visit_qualified_name(self)


class ListNode(ExpressionNode):
    __slots__ = ["values", "type"]

    def __init__(self, values: list[ExpressionNode]):
        self.values = values
        self.type: Maybe[str] = Nothing

    def accept(self, visitor: "FeelVisitor") -> None:
        result = visitor.visit_list(self)

        if result:
            for item in self.values:
                item.accept(visitor)

        visitor.end_visit_list(self)


class IntervalNode(ExpressionNode):
    __slots__ = ["lower", "upper", "lower_inclusive", "upper_inclusive", "type"]

    def __init__(
        self,
        lower: ExpressionNode,
        upper: ExpressionNode,
        lower_inclusive: bool = True,
        upper_inclusive: bool = True,
    ):
        self.lower: ExpressionNode = lower
        self.upper: ExpressionNode = upper
        self.lower_inclusive: bool = lower_inclusive
        self.upper_inclusive: bool = upper_inclusive
        self.type: Maybe[str] = Nothing

    def accept(self, visitor: "FeelVisitor") -> None:
        result = visitor.visit_interval(self)

        if result:
            self.lower.accept(visitor)
            self.upper.accept(visitor)

        visitor.end_visit_interval(self)


class BinaryOperatorNode(ExpressionNode):
    __slots__ = ["left", "right"]

    def __init__(self, left: ExpressionNode, right: ExpressionNode):
        self.left = left
        self.right = right

    def accept(self, visitor: "FeelVisitor") -> None:
        result = visitor.visit_binary_operator(self)

        if result:
            self.left.accept(visitor)
            self.right.accept(visitor)
        visitor.end_visit_binary_operator(self)


class AddNode(BinaryOperatorNode):
    pass


class SubtractNode(BinaryOperatorNode):
    pass


class MultiplyNode(BinaryOperatorNode):
    pass


class DivideNode(BinaryOperatorNode):
    pass


class PowerNode(BinaryOperatorNode):
    pass


class ComparisonOperatorNode(ExpressionNode):
    __slots__ = ["left", "right"]

    def __init__(self, left: ExpressionNode, right: ExpressionNode):
        self.left = left
        self.right = right

    def accept(self, visitor: "FeelVisitor") -> None:
        result = visitor.visit_comparision(self)

        if result:
            self.left.accept(visitor)
            self.right.accept(visitor)
        visitor.end_visit_comparision(self)


class LTNode(ComparisonOperatorNode):
    pass


class GTNode(ComparisonOperatorNode):
    pass


class LENode(ComparisonOperatorNode):
    pass


class GENode(ComparisonOperatorNode):
    pass


class EqualNode(ComparisonOperatorNode):
    pass


class NotEqualNode(ComparisonOperatorNode):
    pass


class ConditionalOperatorNode(ExpressionNode):
    __slots__ = ["left", "right"]

    def __init__(self, left: ExpressionNode, right: ExpressionNode):
        self.left = left
        self.right = right

    def accept(self, visitor: "FeelVisitor") -> None:
        result = visitor.visit_conditional(self)

        if result:
            self.left.accept(visitor)
            self.right.accept(visitor)
        visitor.end_visit_conditional(self)


class AndNode(ConditionalOperatorNode):
    pass


class OrNode(ConditionalOperatorNode):
    pass


class XOrNode(ConditionalOperatorNode):
    pass


class NotNode(ExpressionNode):
    __slots__ = ["expression"]

    def __init__(self, expression: ExpressionNode):
        self.expression = expression

    def accept(self, visitor: "FeelVisitor") -> None:
        result = visitor.visit_not(self)

        if result:
            self.expression.accept(visitor)
        visitor.end_visit_not(self)


class IfNode(ExpressionNode):
    __slots__ = ["condition", "thendo", "elsedo"]

    def __init__(
        self, condition: ExpressionNode, thendo: ExpressionNode, elsedo: ExpressionNode
    ):
        self.condition = condition
        self.thendo = thendo
        self.elsedo = elsedo

    def accept(self, visitor: "FeelVisitor") -> None:
        result = visitor.visit_if(self)

        if result:
            self.condition.accept(visitor)
            self.thendo.accept(visitor)
            self.elsedo.accept(visitor)
        visitor.end_visit_if(self)


class ChooseNode(ExpressionNode):
    __slots__ = ["choices"]

    def __init__(self, choices: ListNode | IntervalNode):
        self.choices = choices

    def accept(self, visitor: "FeelVisitor") -> None:
        result = visitor.visit_choose(self)

        if result:
            self.choices.accept(visitor)
        visitor.end_visit_choose(self)


class TripleNode(ExpressionNode):
    __slots__ = ["target", "inputs", "value"]

    def __init__(self, target: ExpressionNode, inputs: ListNode, value: ExpressionNode):
        self.target = target
        self.inputs = inputs
        self.value = value

    def accept(self, visitor: "FeelVisitor") -> None:
        result = visitor.visit_triple(self)

        if result:
            self.target.accept(visitor)
            self.inputs.accept(visitor)
            self.value.accept(visitor)
        visitor.end_visit_triple(self)


class TripleListNode(ExpressionNode):
    __slots__ = ["triples"]

    def __init__(self, triples: list[TripleNode]):
        self.triples = triples

    def accept(self, visitor: "FeelVisitor") -> None:
        result = visitor.visit_triple_list(self)

        if result:
            for triple in self.triples:
                triple.accept(visitor)

        visitor.end_visit_triple_list(self)


#################
# Generic Visitor
#################


class FeelVisitor:
    def visit_number_literal(self, node: NumberLiteralNode) -> bool:
        return True

    def end_visit_number_literal(self, node: NumberLiteralNode) -> None:
        pass

    def visit_bool_literal(self, node: BoolLiteralNode) -> bool:
        return True

    def end_visit_bool_literal(self, node: BoolLiteralNode) -> None:
        pass

    def visit_qualified_name(self, node: QualifiedNameNode) -> bool:
        return True

    def end_visit_qualified_name(self, node: QualifiedNameNode) -> None:
        pass

    def visit_list(self, node: ListNode) -> bool:
        return True

    def end_visit_list(self, node: ListNode) -> None:
        pass

    def visit_interval(self, node: IntervalNode) -> bool:
        return True

    def end_visit_interval(self, node: IntervalNode) -> None:
        pass

    def visit_binary_operator(self, node: BinaryOperatorNode) -> bool:
        return True

    def end_visit_binary_operator(self, node: BinaryOperatorNode) -> None:
        pass

    def visit_add(self, node: AddNode) -> bool:
        return True

    def end_visit_add(self, node: AddNode) -> None:
        pass

    def visit_subtract(self, node: SubtractNode) -> bool:
        return True

    def end_visit_subtract(self, node: SubtractNode) -> None:
        pass

    def visit_multiply(self, node: MultiplyNode) -> bool:
        return True

    def end_visit_multiply(self, node: MultiplyNode) -> None:
        pass

    def visit_divide(self, node: DivideNode) -> bool:
        return True

    def end_visit_divide(self, node: DivideNode) -> None:
        pass

    def visit_pow(self, node: PowerNode) -> bool:
        return True

    def end_visit_pow(self, node: PowerNode) -> None:
        pass

    def visit_comparision(self, node: ComparisonOperatorNode) -> bool:
        return True

    def end_visit_comparision(self, node: ComparisonOperatorNode) -> None:
        pass

    def visit_conditional(self, node: ConditionalOperatorNode) -> bool:
        return True

    def end_visit_conditional(self, node: ConditionalOperatorNode) -> None:
        pass

    def visit_not(self, node: NotNode) -> bool:
        return True

    def end_visit_not(self, node: NotNode) -> None:
        pass

    def visit_if(self, node: IfNode) -> bool:
        return True

    def end_visit_if(self, node: IfNode) -> None:
        pass

    def visit_choose(self, node: ChooseNode) -> bool:
        return True

    def end_visit_choose(self, node: ChooseNode) -> None:
        pass

    def visit_triple(self, node: TripleNode) -> bool:
        return True

    def end_visit_triple(self, node: TripleNode) -> None:
        pass

    def visit_triple_list(self, node: TripleListNode) -> bool:
        return True

    def end_visit_triple_list(self, node: TripleListNode) -> None:
        pass
