"""Split modules into batches for CheckMods.lean: contiguous segments of a topological order of the imports.

usage: batches.py <source root> <module list> <heavy list> <batch size> <output dir>
Each heavy module is a batch of its own.  Writes <output dir>/b00000.txt ... and prints a summary.
"""
import pathlib, re, sys, heapq

root, modlist, heavylist, size, outdir = sys.argv[1:6]
size = int(size)
root = pathlib.Path(root)
mods = [l.strip() for l in open(modlist) if l.strip()]
heavy = set(l.strip() for l in open(heavylist) if l.strip())
S = set(mods)
strip = lambda s: re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", s, flags=re.S))
deps = {}
for m in mods:
    text = strip((root / pathlib.Path(*m.split('.'))).with_suffix('.lean').read_text(errors='replace'))
    deps[m] = [d for d in re.findall(r"^\s*(?:public\s+)?import\s+(Draft\.\S+)", text, flags=re.M) if d in S]
users = {m: [] for m in mods}
indeg = {m: len(set(deps[m])) for m in mods}
for m in mods:
    for d in set(deps[m]):
        users[d].append(m)
ready = [m for m in mods if indeg[m] == 0]
heapq.heapify(ready)
order = []
while ready:
    m = heapq.heappop(ready)
    order.append(m)
    for u in users[m]:
        indeg[u] -= 1
        if indeg[u] == 0:
            heapq.heappush(ready, u)
if len(order) != len(mods):
    sys.exit(f'import cycle: ordered {len(order)} of {len(mods)}')
out = pathlib.Path(outdir)
out.mkdir(parents=True, exist_ok=True)
for f in out.glob('b*.txt'):
    f.unlink()
batches, cur = [], []
for m in order:
    if m in heavy:
        if cur: batches.append(cur); cur = []
        batches.append([m])
    else:
        cur.append(m)
        if len(cur) >= size:
            batches.append(cur); cur = []
if cur: batches.append(cur)
for i, b in enumerate(batches):
    (out / f'b{i:05d}.txt').write_text('\n'.join(b) + '\n')
print(f'{len(mods)} modules in {len(batches)} batches ({sum(1 for b in batches if b[0] in heavy)} heavy singletons)')
