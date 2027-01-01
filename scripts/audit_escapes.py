#!/usr/bin/env python3
"""Static scan of a Lean 4 source tree for escape hatches.

Zero dependencies, Python 3.10+. Comments and string contents are removed before
matching. This is a textual scan: it complements, and does not replace, a kernel
build with '#print axioms'.

Exit status: 0 = no forbidden hits, 1 = forbidden hits, 2 = nothing could be scanned.
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

CHAR_LITERAL = re.compile(r"'(?:\\x[0-9a-fA-F]{2}|\\u[0-9a-fA-F]{4}|\\.|[^\\'\n])'")
RAW_STRING = re.compile(r'r(#*)"')


def token(word: str) -> re.Pattern[str]:
    """Match a keyword that is not part of a longer Lean identifier."""
    return re.compile(rf"(?<![\w'.«]){word}(?![\w'!?»])")


FORBIDDEN = {
    name: [token(name)]
    for name in (
        "sorry", "admit", "axiom", "native_decide", "implemented_by", "extern", "unsafe",
        "partial", "skipKernelTC", "addDeclWithoutChecking", "run_cmd", "elab", "elab_rules",
    )
}
# Alternative spellings of the same escape hatches.
FORBIDDEN["sorry"].append(re.compile(r"(?<![\w'])sorryAx(?![\w'])"))
FORBIDDEN["native_decide"].append(re.compile(r"\bdecide\s*\+\s*native\b|\bnative\s*:=\s*true\b"))
FORBIDDEN["skipKernelTC"] = [re.compile(r"(?<![\w'])(?:debug\.)?skipKernelTC(?![\w'])")]
FORBIDDEN["addDeclWithoutChecking"] = [re.compile(r"(?<![\w'])addDeclWithoutChecking(?![\w'])")]

INFORMATIONAL = {name: token(name) for name in ("macro", "macro_rules", "syntax")}

DECLARATION = re.compile(
    r"(?<![\w'.])(def|abbrev|theorem|lemma|structure|class|inductive|opaque|axiom|instance)"
    r"\s+((?:«[^»\n]*»|[\w'.?!])+)"
)
NAMESPACE = re.compile(r"^\s*namespace\s+(\S+)")
SECTION = re.compile(r"^\s*(?:(?:noncomputable|public|meta)\s+)*section\b[ \t]*(\S*)")
MUTUAL = re.compile(r"^\s*mutual\b")
END = re.compile(r"^\s*end\b[ \t]*(\S*)")


def strip_lean(source: str) -> str:
    """Blank out comments and string contents, preserving line structure.

    Code inside the braces of s!, m! and f! interpolated strings is kept.
    """
    out = list(source)
    n = len(source)

    def blank(a: int, b: int) -> None:
        for k in range(a, min(b, n)):
            if out[k] != "\n":
                out[k] = " "

    def ident_before(i: int) -> bool:
        return i > 0 and (source[i - 1].isalnum() or source[i - 1] in "_'")

    def string(i: int, interpolated: bool) -> int:
        j = i + 1
        start = j
        while j < n:
            c = source[j]
            if c == "\\":
                j += 2
            elif c == '"':
                blank(start, j)
                return j + 1
            elif c == "{" and interpolated:
                blank(start, j)
                j = code(j + 1, True)
                start = j
            else:
                j += 1
        blank(start, n)
        return n

    def code(i: int, in_braces: bool) -> int:
        depth = 0
        while i < n:
            c = source[i]
            if source.startswith("--", i):
                end = source.find("\n", i)
                end = n if end < 0 else end
                blank(i, end)
                i = end
            elif source.startswith("/-", i):
                level, j = 1, i + 2
                while j < n and level:
                    if source.startswith("/-", j):
                        level, j = level + 1, j + 2
                    elif source.startswith("-/", j):
                        level, j = level - 1, j + 2
                    else:
                        j += 1
                blank(i, j)
                i = j
            elif c == "«":
                end = source.find("»", i)
                i = n if end < 0 else end + 1
            elif c == "r" and not ident_before(i) and (m := RAW_STRING.match(source, i)):
                close = '"' + m.group(1)
                end = source.find(close, m.end())
                end = n if end < 0 else end
                blank(m.end(), end)
                i = end + len(close)
            elif c == '"':
                i = string(i, i >= 2 and source[i - 1] == "!" and source[i - 2] in "smf")
            elif c == "'" and not ident_before(i) and (m := CHAR_LITERAL.match(source, i)):
                blank(i + 1, m.end() - 1)
                i = m.end()
            elif in_braces and c == "{":
                depth += 1
                i += 1
            elif in_braces and c == "}":
                if depth == 0:
                    return i + 1
                depth -= 1
                i += 1
            else:
                i += 1
        return n

    code(0, False)
    return "".join(out)


def target_declarations(stripped: str, target: str):
    """Yield (line number, kind, full name) for declarations whose last component is the target."""
    scopes: list[str | None] = []  # namespace components; None for section and mutual
    short = target.split(".")[-1]
    offset_lines = stripped.split("\n")
    # Declarations may put the name on the following line, so match on the whole text.
    declarations: dict[int, list[tuple[str, str]]] = {}
    for m in DECLARATION.finditer(stripped):
        line = stripped.count("\n", 0, m.start()) + 1
        declarations.setdefault(line, []).append((m.group(1), m.group(2)))
    for lno, line in enumerate(offset_lines, 1):
        if m := NAMESPACE.match(line):
            scopes.extend(m.group(1).split("."))
        elif m := SECTION.match(line):
            scopes.extend([None] * (len(m.group(1).split(".")) if m.group(1) else 1))
        elif MUTUAL.match(line):
            scopes.append(None)
        elif m := END.match(line):
            count = len(m.group(1).split(".")) if m.group(1) else 1
            del scopes[max(len(scopes) - count, 0):]
        for kind, name in declarations.get(lno, []):
            if name.split(".")[-1] != short:
                continue
            if name.startswith("_root_."):
                full = name[len("_root_."):]
            else:
                full = ".".join([s for s in scopes if s is not None] + [name])
            yield lno, kind, full


def scan(root: Path, target: str) -> dict:
    files = sorted(
        p for p in root.rglob("*.lean")
        if p.is_file() and ".lake" not in p.relative_to(root).parts
    )
    forbidden: dict[str, list[str]] = {name: [] for name in FORBIDDEN}
    informational: dict[str, list[str]] = {name: [] for name in INFORMATIONAL}
    definitions: list[dict] = []
    total_lines = 0
    for path in files:
        source = path.read_text(encoding="utf-8", errors="replace")
        stripped = strip_lean(source)
        original = source.split("\n")
        total_lines += len(source.splitlines())
        rel = path.relative_to(root).as_posix()

        def where(lno: int) -> str:
            return f"{rel}:{lno}: {original[lno - 1].strip()[:140]}"

        for lno, line in enumerate(stripped.split("\n"), 1):
            for name, patterns in FORBIDDEN.items():
                for pattern in patterns:
                    forbidden[name].extend(where(lno) for _ in pattern.finditer(line))
            for name, pattern in INFORMATIONAL.items():
                informational[name].extend(where(lno) for _ in pattern.finditer(line))
        for lno, kind, full in target_declarations(stripped, target):
            definitions.append({
                "location": where(lno),
                "kind": kind,
                "full_name": full,
                "redefines_target": full == target.removeprefix("_root_."),
            })
    return {
        "root": str(root),
        "files": len(files),
        "lines": total_lines,
        "forbidden_total": sum(map(len, forbidden.values())),
        "forbidden": forbidden,
        "informational": informational,
        "target": target,
        "target_declarations": definitions,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--root", type=Path, required=True, help="directory to scan")
    parser.add_argument("--target-theorem", default="RiemannHypothesis", help="name to check for redefinition")
    parser.add_argument("--json", type=Path, help="write the full report as JSON")
    args = parser.parse_args()

    root = args.root.resolve()
    if not root.is_dir():
        print(f"error: not a directory: {root}", file=sys.stderr)
        return 2
    report = scan(root, args.target_theorem)
    if report["files"] == 0:
        print(f"error: no .lean files under {root}", file=sys.stderr)
        return 2

    print(f"Escape-hatch audit: {report['files']:,} files, {report['lines']:,} lines")
    print("\nForbidden:")
    for name, hits in report["forbidden"].items():
        print(f"  {name:24s} {len(hits)}")
        for hit in hits[:10]:
            print(f"      {hit}")
    print("\nInformational (non-failing):")
    for name, hits in report["informational"].items():
        print(f"  {name:24s} {len(hits)}")
        for hit in hits[:20]:
            print(f"      {hit}")

    definitions = report["target_declarations"]
    redefinitions = [d for d in definitions if d["redefines_target"]]
    print(f"\nDeclarations ending in '{args.target_theorem}': {len(definitions)}")
    for d in definitions:
        print(f"  {d['kind']} {d['full_name']}  ({d['location']})")
    if redefinitions:
        print(f"WARNING: '{args.target_theorem}' itself is declared {len(redefinitions)} time(s); review these.")
    else:
        print(f"No file declares a top-level '{args.target_theorem}'.")

    if args.json:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    passed = report["forbidden_total"] == 0
    print(f"\n{'PASS' if passed else 'FAIL'}: {report['forbidden_total']} forbidden hit(s)")
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main())
