module

public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked centre-word blocks indexed by a smaller list of boundary prefixes -/

namespace Seven.GateBits

/-- Rank counts the stored prefixes. Their actual mixed-radix numbers
are read from the shared table of scalar representatives. -/
def ModeRow.Ranked (r : ModeRow) (m : PrintModel) (ids : Array Nat) (lo hi : Nat) : Prop :=
  ∀ j, lo ≤ j → j < hi → ∃ b : Chunk, b.number=ids[j]! ∧ r.check m b=true

theorem ModeRow.Ranked.leaf {r : ModeRow} {m : PrintModel} {ids : Array Nat} {j : Nat} (b : Chunk)
    (name : b.number=ids[j]!) (ok : r.check m b=true) : r.Ranked m ids j (j+1) := by
  intro n lo hi
  obtain rfl : n=j := by omega
  exact ⟨b,name,ok⟩

theorem ModeRow.Ranked.append {r : ModeRow} {m : PrintModel} {ids : Array Nat} {a b c : Nat}
    (left : r.Ranked m ids a b) (right : r.Ranked m ids b c) : r.Ranked m ids a c := by
  intro j lo hi
  by_cases led : j < b
  · exact left j lo led
  · exact right j (Nat.le_of_not_gt led) hi

end Seven.GateBits
