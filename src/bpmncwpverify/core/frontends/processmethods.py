from xml.etree.ElementTree import Element

from returns.functions import not_
from returns.pipeline import is_successful
from returns.result import Failure, Result, Success

from bpmncwpverify.builder.process_builder import ProcessBuilder
from bpmncwpverify.core.bpmn import (
    BPMN_XML_NAMESPACE,
    Node,
    Process,
    SequenceFlow,
    Task,
    get_element_type,
)
from bpmncwpverify.core.error import (
    BpmnStructureError,
    Error,
    ErrorException,
)
from bpmncwpverify.core.feel import Feel
from bpmncwpverify.core.frontends.xml_source_map import XmlSourceMap
from bpmncwpverify.core.source_map import ExpressionSource
from bpmncwpverify.core.state import State


def get_process_name(id: str, parts: list[Element]) -> str:
    for part in parts:
        if id == part.attrib.get("processRef"):
            return part.attrib.get("name", id)

    return id


def parse_and_typecheck_optional_feel(
    text: str | None, state: State, source: ExpressionSource | None = None
) -> Result[Feel | None, Error]:
    if not text:
        return Success(None)  # nothing to do

    try:
        feel = Feel.parse(text)
    except ErrorException as exc:
        if source is not None:
            source.remap_error(exc.error)
        return Failure(exc.error)
    type_result = feel.type_check(state)
    if not is_successful(type_result):
        error = type_result.failure()
        if source is not None:
            source.remap_error(error)
        return Failure(error)

    return Success(feel)


def from_xml(
    element: Element,
    participants: list[Element],
    state: State,
    sources: XmlSourceMap | None = None,
    *,
    errors: list[Error] | None = None,
) -> Result["Process", Error]:
    id = element.attrib.get("id")
    if not id:
        return Failure(
            BpmnStructureError("<process>", "Missing required 'id' attribute")
        )

    name: str = get_process_name(id, participants)

    builder = ProcessBuilder(id, name, state)

    def add_element(sub_element: Element) -> Result[None, Error]:
        tag = sub_element.tag.partition("}")[2]

        element_result = get_element_type(tag)
        if not_(is_successful)(element_result):
            return Failure(element_result.failure())
        element_type: type[SequenceFlow] | type[Node] = element_result.unwrap()

        class_object = element_type.from_xml(sub_element)

        # expression
        feel_result = parse_and_typecheck_optional_feel(
            getattr(class_object, "expression", None), state
        )
        if not is_successful(feel_result):
            return Failure(feel_result.failure())

        parsed = feel_result.unwrap()
        if parsed and isinstance(class_object, SequenceFlow):
            class_object.expression = parsed

        # behavior
        behavior = sub_element.find("nullpromela_code", BPMN_XML_NAMESPACE)
        if behavior is None:
            behavior = sub_element.find("bpmn:documentation", BPMN_XML_NAMESPACE)
        behavior_source = (
            sources.text(behavior)
            if sources is not None and behavior is not None
            else None
        )
        feel_result = parse_and_typecheck_optional_feel(
            getattr(class_object, "behavior", None), state, behavior_source
        )
        if not is_successful(feel_result):
            return Failure(feel_result.failure())

        parsed = feel_result.unwrap()
        if parsed and isinstance(class_object, Task):
            class_object.behavior = parsed

        # mainly to check if the Start Event is supported
        verified_result = class_object.verify_element(sub_element, class_object.id)
        if not_(is_successful)(verified_result):
            return Failure(verified_result.failure())

        builder.with_element(class_object)
        return Success(None)

    first_error = len(errors) if errors is not None else 0
    for sub_element in element:
        try:
            result = add_element(sub_element)
        except ErrorException as exc:
            if errors is None:
                raise
            errors.append(exc.error)
        else:
            if not is_successful(result):
                if errors is None:
                    return Failure(result.failure())
                errors.append(result.failure())

    link_flows = errors is None or len(errors) == first_error

    def add_flow(seq_flow: Element) -> Result[None, Error]:
        flow_id = seq_flow.attrib.get("id")
        if not flow_id:
            return Success(None)  # Reported by add_element.
        for attribute in ("sourceRef", "targetRef"):
            if not seq_flow.get(attribute):
                error = BpmnStructureError(
                    flow_id,
                    f"Missing required '{attribute}' attribute",
                )
                if sources is not None:
                    error.location = sources.location(seq_flow)
                return Failure(error)

        expression = seq_flow.attrib.get("name", "")
        source = sources.attribute(seq_flow, "name") if sources is not None else None
        if not link_flows:
            return builder.check_flow_expression(flow_id, expression, source).map(
                lambda _: None
            )
        return builder.with_process_flow(
            flow_id,
            seq_flow.attrib["sourceRef"],
            seq_flow.attrib["targetRef"],
            expression,
            source,
        ).map(lambda _: None)

    for seq_flow in element.findall("bpmn:sequenceFlow", BPMN_XML_NAMESPACE):
        try:
            result = add_flow(seq_flow)
        except ErrorException as exc:
            if errors is None:
                raise
            errors.append(exc.error)
        else:
            if not is_successful(result):
                if errors is None:
                    return Failure(result.failure())
                errors.append(result.failure())

    if errors is not None and len(errors) > first_error:
        return Failure(errors[first_error])
    return builder.with_boundary_events().build()
