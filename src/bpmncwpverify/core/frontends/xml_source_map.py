"""Source positions for an XML tree already validated by defusedxml."""

import re
from xml.etree.ElementTree import Element
from xml.parsers import expat

from bpmncwpverify.core.error import SourceLocation
from bpmncwpverify.core.source_map import (
    ExpressionSource,
    character_offset,
    location_at,
)

_ATTRIBUTE = re.compile(r"([^\s=<>/]+)\s*=\s*(['\"])(.*?)\2", re.DOTALL)


class XmlSourceMap:
    def __init__(self, source: str, root: Element) -> None:
        self.source = source
        self._text: dict[Element, ExpressionSource] = {}
        self._attributes: dict[tuple[Element, str], ExpressionSource] = {}
        self._starts: dict[Element, int] = {}
        elements = iter(root.iter())
        stack: list[Element] = []
        leading_text: set[Element] = set()
        text_parts: dict[Element, list[str]] = {}
        text_offsets: dict[Element, list[int]] = {}
        text_ends: dict[Element, int] = {}
        byte_starts = [0]
        for char in source:
            byte_starts.append(byte_starts[-1] + len(char.encode("utf-8")))
        parser = expat.ParserCreate()
        in_cdata = False

        def position() -> int:
            return character_offset(byte_starts, parser.CurrentByteIndex)

        def start_element(name: str, attributes: dict[str, str]) -> None:
            element = next(elements)
            if stack:
                leading_text.discard(stack[-1])
            stack.append(element)
            leading_text.add(element)
            start = position()
            self._starts[element] = start
            end = start + 1
            quote: str | None = None
            while end < len(source):
                char = source[end]
                if quote:
                    if char == quote:
                        quote = None
                elif char in "\"'":
                    quote = char
                elif char == ">":
                    break
                end += 1
            for match in _ATTRIBUTE.finditer(source, start, end):
                key = match.group(1)
                if key not in element.attrib:
                    continue
                raw = ExpressionSource.from_slice(source, match.start(3), match.end(3))
                value = element.attrib[key]
                # XML normalizes literal attribute whitespace before decoding
                # references. Match each decoded character to its raw span.
                offsets = self._decoded_offsets(raw.text, match.start(3))
                self._attributes[element, key] = ExpressionSource(
                    value, source, offsets
                )

        def end_element(name: str) -> None:
            stack.pop()

        def characters(data: str) -> None:
            if not stack or stack[-1] not in leading_text:
                return
            element = stack[-1]
            start = position()
            cursor = start
            offsets: list[int] = []
            for char in data:
                offsets.append(cursor)
                if not in_cdata and source[cursor] == "&":
                    cursor = source.index(";", cursor) + 1
                elif char == "\n" and source.startswith("\r\n", cursor):
                    cursor += 2
                else:
                    cursor += 1
            text_parts.setdefault(element, []).append(data)
            text_offsets.setdefault(element, []).extend(offsets)
            text_ends[element] = cursor

        def start_cdata() -> None:
            nonlocal in_cdata
            in_cdata = True

        def end_cdata() -> None:
            nonlocal in_cdata
            in_cdata = False

        parser.StartElementHandler = start_element
        parser.EndElementHandler = end_element
        parser.CharacterDataHandler = characters
        parser.StartCdataSectionHandler = start_cdata
        parser.EndCdataSectionHandler = end_cdata
        parser.Parse(source, True)
        for element, parts in text_parts.items():
            self._text[element] = ExpressionSource(
                "".join(parts),
                source,
                tuple(text_offsets[element]) + (text_ends[element],),
            )

    @staticmethod
    def _decoded_offsets(raw: str, start: int) -> tuple[int, ...]:
        offsets: list[int] = []
        cursor = 0
        while cursor < len(raw):
            offsets.append(start + cursor)
            if raw[cursor] == "&":
                cursor = raw.index(";", cursor) + 1
            elif raw.startswith("\r\n", cursor):
                cursor += 2
            else:
                cursor += 1
        return tuple(offsets) + (start + len(raw),)

    def location(self, element: Element) -> SourceLocation:
        return location_at(self.source, self._starts[element])

    def text(self, element: Element) -> ExpressionSource:
        return self._text.get(element) or self._fallback(element, element.text or "")

    def attribute(self, element: Element, name: str) -> ExpressionSource:
        return self._attributes.get((element, name)) or self._fallback(
            element, element.get(name, "")
        )

    def _fallback(self, element: Element, text: str) -> ExpressionSource:
        start = self._starts[element]
        return ExpressionSource(text, self.source, (start,) * (len(text) + 1))
