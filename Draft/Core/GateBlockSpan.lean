module

public import Draft.Core.GatePrintedModels

@[expose] public section

/-! # Combining verified numerical gate blocks without reevaluating their words -/

namespace Seven.GateBits

/-- Prefix numbers in the half-open interval are accompanied by their
checked centre words. Different intervals can live in separate modules. -/
def ModeRow.Span (r : ModeRow) (m : PrintModel) (lo hi : Nat) : Prop :=
  ∀ n, lo ≤ n → n < hi → ∃ b : Chunk, b.number=n ∧ r.check m b=true

theorem ModeRow.Span.leaf {m : PrintModel} {r : ModeRow} (b : Chunk) (good : r.check m b=true) :
    r.Span m b.number (b.number+1) := by
  intro n lo hi
  exact ⟨b,by omega,good⟩

theorem ModeRow.Span.append {m : PrintModel} {r : ModeRow} {lo mid hi : Nat}
    (first : r.Span m lo mid) (last : r.Span m mid hi) : r.Span m lo hi := by
  intro n lower upper
  by_cases inside : n < mid
  · exact first n lower inside
  · exact last n (Nat.le_of_not_gt inside) upper

end Seven.GateBits
