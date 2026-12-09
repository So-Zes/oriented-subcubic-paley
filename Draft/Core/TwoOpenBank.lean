module

public import Mathlib.Data.Fintype.Basic
public import Draft.Core.PairRowIndices
public import Draft.Core.OneOpenData

@[expose] public section

/-!
# Packed certificates for the two-open state families

Each step and each B-to-A closure has an indexed witness. One final
index table per family holds its starts. The terminal checks range over
all legal exterior colours of the run or shared arm.
-/

namespace Seven.TwoOpen

open CleanWindow

private theorem size_pos (g : Family) : 0 < size g := by fin_cases g <;> decide

def index (g : Family) (n : ℕ) : Index g := ⟨n % size g,Nat.mod_lt _ (size_pos g)⟩

def record {g : Family} (rows : Array ℕ) (i : Index g) : ℕ :=
  (rows[i.val/128]! >>> (65*(i.val%128))) % (2^65)

def witness (g : Family) (w k : ℕ) : Index g := index g ((w >>> (13*k)) % 8192)

/-- Recover the transition and closing witnesses of one row from a group of 32. -/
def rowAnswers (g : Family) (hints : Array (ℕ × ℕ)) (i : ℕ) : ℕ × ℕ :=
  let block := hints[i/32]!
  let width := if isE g then 91 else 364
  ((block.1 >>> (width*(i%32))) % (2^width), (block.2 >>> (60*(i%32))) % (2^60))

def terminal (g : Family) (w : ℕ) (p : Pair) : Prop :=
  if isE g then side w = false → (eEnds w (origin g) (origin g+OneOpen.arm (second p))).val ≠ 0
  else (bothEnds w (origin g) (delta (first p)) (origin g+delta (second p))).val ≠ 0

def closed (g : Family) (w : ℕ) (i : Fin 6) (target : OneOpen.Index) : Bool :=
  isE g || side w || OneOpen.check (OneOpen.record target) true false (oneEnds w (origin g) (fromFirst i)
    ((if fromFirst i then 0 else origin g)+delta (third i)))

/-- A proof for a single record, decoded from this row's transition and
closing witnesses. -/
def RowCheck (g : Family) (rows : Array ℕ) (i : Index g) (witnesses closures : ℕ) : Prop :=
  (∀ l : Fin 28, stepTest g (record rows i) (record rows (witness g witnesses l.val)) l = true) ∧
  (∀ p : Pair, terminal g (record rows i) p) ∧
  (∀ k : Fin 6, closed g (record rows i) k (OneOpen.packedIndex closures k.val) = true)

instance (g : Family) (w : ℕ) (p : Pair) : Decidable (terminal g w p) := by unfold terminal; infer_instance

instance (g : Family) (rows : Array ℕ) (i : Index g) (answers ends : ℕ) : Decidable (RowCheck g rows i answers ends) := by
  unfold RowCheck
  infer_instance

/-- Each start has a witness in the same bank. Unused one-arm indices in
an E start carry no condition. -/
def StartCheck (g : Family) (rows seeds : Array ℕ) : Prop :=
  if isE g then ∀ i : OneOpen.Index, OneOpen.side (OneOpen.record i) = false →
    OneOpen.previous (OneOpen.record i) = false → check (record rows (witness g seeds[i.val/32]! (i.val%32)))
      true false (eStart (OneOpen.record i) g) = true
  else ∀ t : Bool, check (record rows (witness g seeds[0]! t.toNat)) t false (bStart (origin g) t) = true

instance (g : Family) (rows seeds : Array ℕ) : Decidable (StartCheck g rows seeds) := by unfold StartCheck; infer_instance

end Seven.TwoOpen
