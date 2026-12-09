"""Translate positions in extracted expressions back to their source files."""

import html
import re
from bisect import bisect_right
from dataclasses import dataclass

from bpmncwpverify.core.error import Error, SourceLocation


def locate_parse_error(error: Error, exception: Exception) -> Error:
    location = getattr(exception, "location", None)
    if isinstance(location, SourceLocation):
        error.location = location
    return error


def location_at(source: str, offset: int, length: int = 0) -> SourceLocation:
    return SourceLocation(
        source.count("\n", 0, offset) + 1,
        offset - source.rfind("\n", 0, offset),
        length,
    )


@dataclass(frozen=True)
class ExpressionSource:
    text: str
    source: str
    # Character offsets in source, including a final entry for EOF.
    offsets: tuple[int, ...]

    @classmethod
    def from_slice(cls, source: str, start: int, end: int) -> "ExpressionSource":
        return cls(source[start:end], source, tuple(range(start, end + 1)))

    def with_cleaned_text(self, text: str) -> "ExpressionSource":
        """Keep exact offsets through entity decoding and whitespace cleanup.

        HTML removal and expression reconstruction can introduce new syntax.
        For those transformations, use the original expression's start rather
        than presenting a guessed character position as exact.
        """
        decoded = self
        for _ in range(5):
            chars: list[str] = []
            offsets: list[int] = []
            end = 0
            for match in re.finditer(
                r"&(?:#[xX][0-9a-fA-F]+;?|#\d+;?|\w+;?)", decoded.text
            ):
                chars.extend(decoded.text[end : match.start()])
                offsets.extend(decoded.offsets[end : match.start()])
                replacement = html.unescape(match.group())
                chars.extend(replacement)
                if replacement == match.group():
                    offsets.extend(decoded.offsets[match.start() : match.end()])
                else:
                    offsets.extend([decoded.offsets[match.start()]] * len(replacement))
                end = match.end()
            chars.extend(decoded.text[end:])
            offsets.extend(decoded.offsets[end:-1])
            result = ExpressionSource(
                "".join(chars), self.source, tuple(offsets) + (decoded.offsets[-1],)
            )
            if result.text == decoded.text:
                break
            decoded = result

        positions = [
            (char, decoded.offsets[index])
            for index, char in enumerate(decoded.text)
            if not char.isspace()
        ]
        if "".join(char for char, _ in positions) != "".join(text.split()):
            anchor = positions[0][1] if positions else self.offsets[0]
            return ExpressionSource(text, self.source, (anchor,) * (len(text) + 1))

        mapped: list[int] = []
        cursor = 0
        for char in text:
            if char.isspace():
                anchor = (
                    positions[cursor][1]
                    if cursor < len(positions)
                    else decoded.offsets[-1]
                )
            else:
                anchor = positions[cursor][1]
                cursor += 1
            mapped.append(anchor)
        return ExpressionSource(
            text, self.source, tuple(mapped) + (decoded.offsets[-1],)
        )

    def remap_error(self, error: Error) -> Error:
        location = error.location
        if location is None:
            return error
        starts = [0] + [i + 1 for i, char in enumerate(self.text) if char == "\n"]
        offset = starts[location.line - 1] + location.column - 1
        start = self.offsets[offset]
        end = self.offsets[offset + location.length]
        error.location = location_at(self.source, start, end - start)
        return error


def character_offset(byte_starts: list[int], byte_offset: int) -> int:
    """Expat reports UTF-8 byte offsets; the rest of the parsers use characters."""
    return bisect_right(byte_starts, byte_offset) - 1
