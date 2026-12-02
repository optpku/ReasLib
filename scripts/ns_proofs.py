"""Replay proof-only edits recorded against a reviewed NS source digest."""
import hashlib


def apply_proofs(text, recipe, header_imports):
    header, *rows = recipe.read_text().splitlines()
    digest, *imports = header.split()
    if hashlib.sha256(text.encode()).hexdigest() != digest:
        raise ValueError(f"source changed; review {recipe}")

    # Each row names a theorem and replaces only its right-hand side. Locations
    # use one-based lines and the number of characters through the final ':='.
    lines = text.splitlines(keepends=True)
    edits = []
    # Indented continuation lines keep longer Lean terms readable in the
    # generated module. Existing single-line records have the same output.
    records = []
    for row in rows:
        if row.startswith("    "):
            if not records:
                raise ValueError(f"proof continuation without a record in {recipe}")
            records[-1] += "\n" + row
        else:
            records.append(row)
    for row in records:
        span, theorem, term = row.split("\t")
        start, last = span.split("-")
        first, column = map(int, start.split(":"))
        first -= 1
        last = int(last)
        if not (0 <= first < last <= len(lines) and lines[first][:column].endswith(":=")):
            raise ValueError(f"invalid proof location for {theorem} in {recipe}")
        edits.append((first, last, lines[first][:column] + "\n  " + term + "\n"))
    previous = len(lines)
    for first, last, replacement in sorted(edits, reverse=True):
        if last > previous:
            raise ValueError(f"overlapping proof locations in {recipe}")
        lines[first:last] = [replacement]
        previous = first
    result = "".join(lines)
    end = list(header_imports(result))[-1][1]
    return result[:end] + "".join("\nimport " + mod for mod in imports) + result[end:]
