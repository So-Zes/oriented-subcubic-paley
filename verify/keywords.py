"""Scan the Lean sources under Draft/ and Solution.lean for keywords that could hide an unproved step or trusted code.

usage: python3 verify/keywords.py <repository root>
Comments and string literals are ignored.  Exits with 1 if any keyword is found.
"""
import pathlib
import re
import sys

FORBIDDEN = ["sorry", "admit", "axiom", "unsafe", "implemented_by", "extern",
             "skipKernelTC", "native_decide", "ofReduceBool", "ofReduceNat"]
PAT = re.compile(r"(?<![A-Za-z0-9_'!?])(" + "|".join(FORBIDDEN) + r")(?![A-Za-z0-9_'!?])")


def strip_comments(src):
    out, i, n, depth, in_str = [], 0, len(src), 0, False
    while i < n:
        c = src[i]
        if depth > 0:
            if src.startswith("/-", i):
                depth += 1; i += 2; continue
            if src.startswith("-/", i):
                depth -= 1; i += 2; continue
            if c == "\n":
                out.append("\n")
            i += 1; continue
        if in_str:
            out.append(c)
            if c == "\\" and i + 1 < n:
                out.append(src[i + 1]); i += 2; continue
            if c == '"':
                in_str = False
            i += 1; continue
        if src.startswith("--", i):
            j = src.find("\n", i); i = n if j < 0 else j; continue
        if src.startswith("/-", i):
            depth = 1; i += 2; continue
        if c == "'" and i + 2 < n and src[i + 2] == "'":
            out.append(src[i:i + 3]); i += 3; continue
        if c == '"':
            in_str = True
        out.append(c); i += 1
    return "".join(out)


root = pathlib.Path(sys.argv[1])
files = sorted((root / "Draft").rglob("*.lean"))
# Solution.lean proves the statements of Challenge.lean (whose `sorry` is intended).
files += [f for f in [root / "Solution.lean"] if f.exists()]
bad = 0
for f in files:
    text = strip_comments(f.read_text(encoding="utf-8", errors="replace"))
    for lineno, line in enumerate(text.splitlines(), 1):
        for m in PAT.finditer(line):
            print(f"  {f.relative_to(root)}:{lineno}: '{m.group(1)}' in: {line.strip()}")
            bad += 1
print(f"scanned {len(files)} file(s), {bad} hit(s)")
sys.exit(1 if bad else 0)
