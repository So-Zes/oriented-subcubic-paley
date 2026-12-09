#!/usr/bin/env bash
# Independent check of the formal proof in this repository.
#
# Usage, from the repository root after `lake exe cache get`:
#   bash verify/verify.sh [workers]
#
# 1. scans the Lean sources for keywords that could hide an unproved step,
# 2. builds the final theorems with warnings treated as errors,
# 3. checks that the five final theorems state exactly the definitions in Draft/Parts/Contract.lean
#    and lists the axioms they depend on (only propext, Quot.sound and Classical.choice are accepted),
# 4. re-checks every declaration of every Draft module with the Lean kernel, in the manner of
#    lean4checker: the modules are split into contiguous segments of a topological order of the
#    imports, and each segment is replayed into the kernel in a fresh process (verify/CheckMods.lean).
#    The modules listed in verify/heavy.txt are replayed one at a time at the end; a few of them
#    need more than 12 GB of memory.
set -uo pipefail
cd "$(dirname "$0")/.." || exit 1
WORKERS="${1:-4}"
OUT=verify/out
rm -rf "$OUT"; mkdir -p "$OUT"
STANDARD_AXIOMS="propext Classical.choice Quot.sound"
fail() { echo; echo "VERIFICATION FAILED: $*"; exit 1; }
step() { echo; echo "== $* =="; }

step "1/4 keyword scan"
python3 verify/keywords.py . || fail "forbidden keyword found"

step "2/4 lake build --wfail Draft.Milestones Draft.Parts.Contract Solution"
lake build --wfail Draft.Milestones Draft.Parts.Contract Solution > "$OUT/build.log" 2>&1
rc=$?
tail -n 3 "$OUT/build.log"
[ $rc -eq 0 ] || fail "build failed (exit $rc), see $OUT/build.log"
grep -qE '(^|[[:space:]])(warning|error)(:| )' "$OUT/build.log" && fail "build reported warnings or errors"

step "3/4 statements and axioms of the final theorems"
LEAN_NUM_THREADS=1 lake env lean --run verify/CheckFinal.lean \
  core_step "ObstructionTheorem->CoreStep" core_all CoreAll milestone_a MilestoneA \
  milestone_b MilestoneB main_theorem MainTheorem > "$OUT/final.log" 2>&1
rc=$?
cat "$OUT/final.log"
[ $rc -eq 0 ] || fail "statement check exited with $rc"
for t in core_step core_all milestone_a milestone_b main_theorem; do
  grep -q "^STATEMENT OK $t " "$OUT/final.log" || fail "no statement check for $t"
  axs=$(grep -m1 "^AXIOMS $t: " "$OUT/final.log" | sed -E 's/^AXIOMS [a-z_]+: \[(.*)\]$/\1/' | tr -d ' ' | tr ',' '\n' | grep -v '^$')
  for a in $axs; do
    case " $STANDARD_AXIOMS " in *" $a "*) ;; *) fail "non-standard axiom $a in $t" ;; esac
  done
done

step "4/4 kernel re-check of every Draft module"
find Draft -name '*.lean' | sed 's#\.lean$##; s#/#.#g' | sort > "$OUT/modules.txt"
python3 verify/batches.py . "$OUT/modules.txt" verify/heavy.txt 40 "$OUT/batches" || fail "cannot split the modules into batches"
grep -lxFf verify/heavy.txt "$OUT"/batches/b*.txt > "$OUT/batches-heavy.txt" || true
ls "$OUT"/batches/b*.txt | grep -vxFf "$OUT/batches-heavy.txt" > "$OUT/batches-light.txt" || true
echo "$(wc -l < "$OUT/batches-light.txt") batches with $WORKERS workers, then $(wc -l < "$OUT/batches-heavy.txt") heavy modules one at a time"
export LEAN_NUM_THREADS=1
run_batch='lake env lean --run verify/CheckMods.lean "$0" 2>&1 | grep -E "^(OK|FAILED) " || sed "s/^/FAILED /; s/\$/ (no result: the process died)/" "$0"'
xargs -a "$OUT/batches-light.txt" -P "$WORKERS" -I{} sh -c "$run_batch" {} >> "$OUT/replay.log"
while read -r b; do sh -c "$run_batch" "$b"; done < "$OUT/batches-heavy.txt" >> "$OUT/replay.log"
nmods=$(wc -l < "$OUT/modules.txt")
nok=$(grep '^OK ' "$OUT/replay.log" | awk '{print $2}' | sort -u | comm -12 - "$OUT/modules.txt" | wc -l)
nbad=$(grep -c '^FAILED ' "$OUT/replay.log")
ndecl=$(awk '/^OK /{s+=$3} END{print s+0}' "$OUT/replay.log")
grep '^FAILED ' "$OUT/replay.log" | head -5
[ "$nbad" -eq 0 ] && [ "$nok" -eq "$nmods" ] || fail "kernel re-check: $nok of $nmods modules OK, $nbad failed (see $OUT/replay.log)"
echo "KERNEL RECHECK OK ($nok modules, $ndecl declarations)"
echo
echo "VERIFIED: core_step, core_all, milestone_a, milestone_b, main_theorem"
