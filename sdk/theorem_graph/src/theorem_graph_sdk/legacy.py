"""Parse literal data embedded in historical curated theorem maps."""

from __future__ import annotations

import json
import re

_JS_PART = re.compile(r'''"(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)*'|/\\*[\\s\\S]*?\\*/|//[^\\r\\n]*''')


def literal_items(script: str) -> list[dict]:
    """Read one JSON-like ITEMS array without executing JavaScript."""
    masked = _JS_PART.sub(lambda match: " " * len(match[0]), script)
    assignments = list(re.finditer(r"\b(?:var|let|const)\s+ITEMS\s*=\s*(\[)", masked))
    if len(assignments) != 1 or len(re.findall(r"\bITEMS\s*=", masked)) != 1:
        raise ValueError("missing or ambiguous literal curated items")
    start = assignments[0].start(1)
    depth = 0
    end = None
    for position in range(start, len(masked)):
        if masked[position] == "[":
            depth += 1
        elif masked[position] == "]":
            depth -= 1
            if depth == 0:
                end = position + 1
                break
    if end is None or not masked[end:].lstrip().startswith(";"):
        raise ValueError("curated items must be a complete literal assignment")
    literal = script[start:end]
    chunks = []
    position = 0
    for match in _JS_PART.finditer(literal):
        chunks.append(re.sub(r"([,{]\s*)([A-Za-z_$][\w$]*)\s*:", r'\1"\2":', literal[position:match.start()]))
        chunks.append(" " if match[0].startswith(("//", "/*")) else match[0])
        position = match.end()
    chunks.append(re.sub(r"([,{]\s*)([A-Za-z_$][\w$]*)\s*:", r'\1"\2":', literal[position:]))
    value = json.loads("".join(chunks))
    if not isinstance(value, list) or not value or not all(isinstance(item, dict) for item in value):
        raise ValueError("no published curated graph statements")
    return value
