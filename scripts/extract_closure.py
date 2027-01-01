#!/usr/bin/env python3
"""Compute the exact transitive import closure of one or more modules in a Lean 4 repository.

Zero dependencies, Python 3.10+.

Example:
    python3 extract_closure.py --repo path/to/repo \\
        --entry GaussianModel.Foundations.RiemannHypothesisAndCodes \\
        --manifest-json closure.json --out closure/

Only modules whose source file exists under the repository are followed.
Other imports (Mathlib, Std, ...) are listed as external.
"""
from __future__ import annotations

import argparse
import json
import re
import shutil
import sys
from collections import deque
from pathlib import Path

CHAR_LITERAL = re.compile(r"'(?:\\x[0-9a-fA-F]{2}|\\u[0-9a-fA-F]{4}|\\.|[^\\'\n])'")
RAW_STRING = re.compile(r'r(#*)"')
MODULE_HEADER = re.compile(r"\s*(?:(?:module|prelude)\b\s*)*")
IMPORT = re.compile(
    r"\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?((?:«[^»\n]*»|[^\s«»])+)"
)
MODULE_PART = re.compile(r"«([^»]*)»|([^.«»]+)")


def strip_lean(source: str) -> str:
    """Blank out comments and string contents, preserving line structure.

    Handles '--' line comments, nested '/- -/' block comments (including doc
    comments), ordinary, raw and interpolated strings, and character literals.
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


def module_parts(name: str) -> list[str]:
    return [a or b for a, b in MODULE_PART.findall(name)]


def parse_imports(source: str) -> list[str]:
    """Return the module names imported by a Lean file header."""
    text = strip_lean(source.lstrip("\ufeff"))
    pos = MODULE_HEADER.match(text).end()
    imports: list[str] = []
    while m := IMPORT.match(text, pos):
        imports.append(".".join(module_parts(m.group(1))))
        pos = m.end()
    return imports


def find_module(repo: Path, src_dirs: list[str], module: str) -> Path | None:
    parts = module_parts(module)
    if not parts or any(p in ("", ".", "..") or "/" in p for p in parts):
        return None
    for src in src_dirs:
        candidate = repo / src / Path(*parts[:-1]) / f"{parts[-1]}.lean"
        if candidate.is_file():
            return candidate
    return None


def build_closure(repo: Path, src_dirs: list[str], entries: list[str]):
    modules: dict[str, dict] = {}
    external: set[str] = set()
    queue: deque[tuple[str, int]] = deque()
    seen: set[str] = set()
    for entry in entries:
        if find_module(repo, src_dirs, entry) is None:
            raise SystemExit(f"error: entry module not found in repository: {entry}")
        if entry not in seen:
            seen.add(entry)
            queue.append((entry, 0))
    # Breadth-first order makes 'dist' the shortest import distance from any entry.
    while queue:
        name, dist = queue.popleft()
        path = find_module(repo, src_dirs, name)
        raw = path.read_bytes()
        deps: list[str] = []
        for imported in parse_imports(raw.decode("utf-8", errors="replace")):
            if find_module(repo, src_dirs, imported) is None:
                external.add(imported)
                continue
            if imported not in deps:
                deps.append(imported)
            if imported not in seen:
                seen.add(imported)
                queue.append((imported, dist + 1))
        modules[name] = {
            "path": path.relative_to(repo).as_posix(),
            "lines": len(raw.splitlines()),
            "height": 0,
            "dist": dist,
            "deps": deps,
        }
    compute_heights(modules)
    return modules, sorted(external)


def compute_heights(modules: dict[str, dict]) -> None:
    """Height is 0 for a module with no local imports, else 1 + max height of its imports."""
    pending = {name: len(info["deps"]) for name, info in modules.items()}
    users: dict[str, list[str]] = {name: [] for name in modules}
    for name, info in modules.items():
        for dep in info["deps"]:
            users[dep].append(name)
    ready = deque(name for name, count in pending.items() if count == 0)
    done = 0
    while ready:
        name = ready.popleft()
        done += 1
        for user in users[name]:
            modules[user]["height"] = max(modules[user]["height"], modules[name]["height"] + 1)
            pending[user] -= 1
            if pending[user] == 0:
                ready.append(user)
    if done != len(modules):
        cyclic = sorted(name for name, count in pending.items() if count)
        raise SystemExit(f"error: import cycle involving: {', '.join(cyclic[:10])}")


def print_summary(modules: dict[str, dict], external: list[str], entries: list[str], depth: int) -> None:
    groups: dict[str, list[int]] = {}
    for info in modules.values():
        directory = info["path"].split("/")[:-1]
        key = "/".join(directory[:depth]) or "."
        row = groups.setdefault(key, [0, 0])
        row[0] += 1
        row[1] += info["lines"]
    total_lines = sum(info["lines"] for info in modules.values())
    width = max([len("Directory"), len("TOTAL"), *map(len, groups)])
    print(f"Entries: {', '.join(entries)}")
    print(f"{'Directory':<{width}}  {'Files':>8}  {'Lines':>12}")
    print("-" * (width + 24))
    for key, (files, lines) in sorted(groups.items(), key=lambda kv: (-kv[1][1], kv[0])):
        print(f"{key:<{width}}  {files:>8,}  {lines:>12,}")
    print("-" * (width + 24))
    print(f"{'TOTAL':<{width}}  {len(modules):>8,}  {total_lines:>12,}")
    print(f"DAG height: {max(i['height'] for i in modules.values())}")
    print(f"Max distance from entry: {max(i['dist'] for i in modules.values())}")
    print(f"External imports: {len(external)}")


def copy_closure(repo: Path, out: Path, modules: dict[str, dict], force: bool) -> None:
    if out == repo:
        raise SystemExit("error: --out must differ from --repo")
    pairs = [(repo / info["path"], out / info["path"]) for info in modules.values()]
    if not force:
        clashes = [d for s, d in pairs if d.exists() and d.read_bytes() != s.read_bytes()]
        if clashes:
            raise SystemExit(
                f"error: {len(clashes)} destination files differ (first: {clashes[0]}); "
                "use --force to overwrite"
            )
    for source, destination in pairs:
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, destination)
    print(f"Copied {len(pairs):,} files to {out}")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--repo", type=Path, required=True, help="Lean 4 repository root")
    parser.add_argument("--entry", action="append", required=True, help="entry module (repeatable)")
    parser.add_argument("--src-dir", action="append", help="source directory inside the repo (repeatable, default: .)")
    parser.add_argument("--out", type=Path, help="copy closure files verbatim into this directory")
    parser.add_argument("--manifest-json", type=Path, help="write the closure DAG as JSON")
    parser.add_argument("--stats-only", action="store_true", help="print the summary and write nothing")
    parser.add_argument("--depth", type=int, default=3, help="directory depth of the summary table")
    parser.add_argument("--force", action="store_true", help="overwrite differing files under --out")
    args = parser.parse_args()

    if args.stats_only and (args.out or args.manifest_json):
        parser.error("--stats-only cannot be combined with --out or --manifest-json")
    repo = args.repo.resolve()
    if not repo.is_dir():
        parser.error(f"not a directory: {repo}")

    modules, external = build_closure(repo, args.src_dir or ["."], args.entry)
    print_summary(modules, external, args.entry, max(args.depth, 1))

    if args.out:
        copy_closure(repo, args.out.resolve(), modules, args.force)
    if args.manifest_json:
        manifest = {
            "entries": args.entry,
            "total_files": len(modules),
            "total_lines": sum(i["lines"] for i in modules.values()),
            "external_imports": external,
            "modules": dict(sorted(modules.items())),
        }
        args.manifest_json.parent.mkdir(parents=True, exist_ok=True)
        args.manifest_json.write_text(json.dumps(manifest, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        print(f"Wrote manifest to {args.manifest_json}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
