module

public import Draft.Core.EndCapMarks

@[expose] public section

/-!
# Every obstruction uses at least four marks

A long chain has two disjoint ends, each of which needs three marks.
For the other cases we use the
finite-model certificate, which also detects two pentagons sharing an edge.
-/

namespace Seven
namespace MarkTable
open ChainEnds

/-- Lemma 9.1 in the subgraph formulation. Directions along a subdivided
mark are immaterial to the girth and pentagon arguments. -/
theorem obstruction_four_marks {S G M : Finset (ℕ × ℕ)} {z : (ℕ × ℕ) → ℕ}
    (bad : Obstruction S) (marks : MarkedCopy S G M z) (girth : Girth5 G)
    (sep : NoSharedPentagon G) : 4 ≤ M.card := by
  rcases obstruction_models bad with long | ⟨l, shape, copy⟩
  · exact (by decide : 4 ≤ 6).trans (Cap.six_marks long marks girth sep)
  · exact model_four_marks shape copy marks girth sep

theorem MarkedCopy.obstruction_free {A G M : Finset (ℕ × ℕ)} {z : (ℕ × ℕ) → ℕ}
    (h : MarkedCopy A G M z) (girth : Girth5 G) (sep : NoSharedPentagon G)
    (small : M.card < 4) : ∀ S ⊆ A, ¬ Obstruction S := by
  intro S sub bad
  have bound := obstruction_four_marks bad (h.restrict sub) girth sep
  exact (Nat.not_lt_of_ge (bound.trans (Finset.card_le_card Finset.inter_subset_right))) small

end MarkTable
end Seven
