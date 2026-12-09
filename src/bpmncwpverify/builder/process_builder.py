from returns.functions import not_
from returns.pipeline import is_successful
from returns.result import Failure, Result, Success

from bpmncwpverify.core.bpmn import Node, Process, SequenceFlow, Task
from bpmncwpverify.core.error import (
    BpmnFlowTypeError,
    BpmnStructureError,
    Error,
    ErrorException,
    FlowExpressionError,
    get_error_message,
)
from bpmncwpverify.core.feel import Feel
from bpmncwpverify.core.source_map import ExpressionSource
from bpmncwpverify.core.state import State
from bpmncwpverify.visitors.bpmnchecks.bpmnvalidate import validate_process


class ProcessBuilder:
    __slots__ = ["_process", "_state"]

    def __init__(self, id: str, name: str, state: State) -> None:
        self._process = Process(id, name)
        self._state = state

    def with_element(self, element: SequenceFlow | Node) -> "ProcessBuilder":
        self._process[element.id] = element
        return self

    def with_boundary_events(self) -> "ProcessBuilder":
        all_items = self._process.all_items()

        for bpmn_object in all_items.values():
            if isinstance(bpmn_object, Task.BoundaryEvent):
                parent_id = bpmn_object.parent_task
                if parent_id not in all_items:
                    raise ErrorException(
                        BpmnStructureError(
                            bpmn_object.id,
                            f"Boundary event references a missing parent task ID: {parent_id}",
                        )
                    )

                parent_task = all_items[parent_id]
                if not isinstance(parent_task, Task):
                    raise ErrorException(
                        BpmnStructureError(
                            bpmn_object.id,
                            f"Boundary event is attached to non-Task object: {type(parent_task).__name__}",
                        )
                    )

                parent_task.add_boundary_event(bpmn_object)

        return self

    def with_process_flow(
        self,
        flow_id: str,
        source_ref: str,
        target_ref: str,
        expression: str,
        expression_source: ExpressionSource | None = None,
    ) -> Result["ProcessBuilder", Error]:
        flow = self._process[flow_id]
        source_node = self._process[source_ref]
        target_node = self._process[target_ref]

        if (
            not isinstance(flow, SequenceFlow)
            or not isinstance(source_node, Node)
            or not isinstance(target_node, Node)
        ):
            return Failure(BpmnFlowTypeError(flow_id))

        result = self.check_flow_expression(flow_id, expression, expression_source)
        if not is_successful(result):
            return Failure(result.failure())
        feel_expression = result.unwrap()
        if feel_expression is not None:
            flow.expression = feel_expression

        flow.source_node = source_node
        flow.target_node = target_node

        source_node.add_out_flow(flow)
        target_node.add_in_flow(flow)
        return Success(self)

    def check_flow_expression(
        self,
        flow_id: str,
        expression: str,
        expression_source: ExpressionSource | None = None,
    ) -> Result[Feel | None, Error]:
        if not expression:
            return Success(None)
        try:
            feel_expression = Feel.parse(expression)
        except ErrorException as exc:
            if expression_source is not None:
                expression_source.remap_error(exc.error)
            return Failure(exc.error)
        type_result = feel_expression.type_check(self._state)

        if not_(is_successful)(type_result):
            inner = type_result.failure()
            error = FlowExpressionError(flow_id, expression, get_error_message(inner))
            error.location = inner.location
        elif type_result.unwrap() != "bool":
            error = FlowExpressionError(
                flow_id, expression, "Flow expression must evaluate to a bool"
            )
            error.location = feel_expression.ast.location
        else:
            return Success(feel_expression)
        if expression_source is not None:
            expression_source.remap_error(error)
        return Failure(error)

    def build(self) -> Result[Process, Error]:
        return validate_process(self._process)
