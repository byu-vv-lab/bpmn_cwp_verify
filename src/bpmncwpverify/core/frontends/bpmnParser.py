from xml.etree.ElementTree import Element

from returns.pipeline import is_successful
from returns.result import Failure, Result

from bpmncwpverify.builder.bpmn_builder import BpmnBuilder
from bpmncwpverify.core.bpmn import (
    BPMN_XML_NAMESPACE,
    Bpmn,
    MessageFlow,
)
from bpmncwpverify.core.error import BpmnStructureError, Error, ErrorException
from bpmncwpverify.core.frontends.processmethods import from_xml as process_from_xml
from bpmncwpverify.core.frontends.xml_source_map import XmlSourceMap
from bpmncwpverify.core.state import State
from bpmncwpverify.visitors.bpmn_graph_visitor import GraphVizVisitor


def from_xml(
    root: Element,
    state: State,
    sources: XmlSourceMap | None = None,
    *,
    errors: list[Error] | None = None,
) -> Result["Bpmn", Error]:
    if root.tag != f"{{{BPMN_XML_NAMESPACE['bpmn']}}}definitions":
        return Failure(
            BpmnStructureError(root.tag, "Expected a BPMN definitions root element")
        )

    ##############
    # Build and add processes
    ##############
    processes = root.findall("bpmn:process", BPMN_XML_NAMESPACE)
    collab = root.find("bpmn:collaboration", BPMN_XML_NAMESPACE)

    if collab is not None:
        participants = collab.findall("bpmn:participant", BPMN_XML_NAMESPACE)
    else:
        participants = []

    bpmn_builder = BpmnBuilder()
    first_error = len(errors) if errors is not None else 0
    for process_element in processes:
        # This is for filtering out dummy processes that some tools add
        if process_element.attrib.get("processType", "Private") == "Public":
            continue

        before_process = len(errors) if errors is not None else 0
        try:
            process = process_from_xml(
                process_element, participants, state, sources, errors=errors
            )
        except ErrorException as exc:
            if errors is None:
                raise
            errors.append(exc.error)
        else:
            if is_successful(process):
                bpmn_builder = bpmn_builder.with_process(process.unwrap())
            elif errors is None:
                return Failure(process.failure())
            elif len(errors) == before_process:
                errors.append(process.failure())

    if errors is not None and len(errors) > first_error:
        return Failure(errors[first_error])

    ##############
    # Build and add messages
    ##############
    if collab is not None:
        # TODO: write test for messages in the bpmn diagram
        bpmn_builder = bpmn_builder.with_process_elements()
        for msg_flow in collab.findall("bpmn:messageFlow", BPMN_XML_NAMESPACE):
            source_ref, target_ref = (
                msg_flow.get("sourceRef"),
                msg_flow.get("targetRef"),
            )

            try:
                message = MessageFlow.from_xml(msg_flow)
                if not source_ref or not target_ref:
                    attribute = "sourceRef" if not source_ref else "targetRef"
                    raise ErrorException(
                        BpmnStructureError(
                            message.id, f"Missing required '{attribute}' attribute"
                        )
                    )
                bpmn_builder = bpmn_builder.with_message(
                    message, source_ref, target_ref
                )
            except ErrorException as exc:
                if sources is not None:
                    exc.error.location = sources.location(msg_flow)
                if errors is None:
                    return Failure(exc.error)
                errors.append(exc.error)

    if errors is not None and len(errors) > first_error:
        return Failure(errors[first_error])
    return bpmn_builder.build()


def generate_graph_viz(bpmn: Bpmn) -> None:
    for process in range(len(bpmn.processes)):
        graph_viz_visitor = GraphVizVisitor(process + 1)

        bpmn.accept(graph_viz_visitor)

        graph_viz_visitor.dot.render("graphs/bpmn_graph.gv", format="png")  # type: ignore[unused-ignore]
