module

public import Draft.Core.QueryMasks

@[expose] public section

/-! # Recovering every inequality from the two Paley arcs -/

namespace Seven.NamedQuery.BoundaryMasks

theorem ofPaleyArcs {V : Type*} (rad : List ℕ) (d : ℕ → ℕ) (b : V → Fin 7)
    (arc : V → V → ℕ) (valid : Slice.Ok rad d)
    (edges : ∀ i j, (arc i j).testBit (Slice.enc rad d) = true ↔ paley (b i) (b j)) :
    (⟨Slice.ones rad,arc,fun i j => arc i j ||| arc j i⟩ : BoundaryMasks V).Encodes (Slice.enc rad d) b := by
  constructor
  · exact Slice.ones_bit valid
  · exact edges
  · intro i j
    change (arc i j ||| arc j i).testBit (Slice.enc rad d) = true ↔ b i ≠ b j
    rw [Nat.testBit_or,Bool.or_eq_true,edges,edges]
    exact (by decide +kernel : ∀ x y : Fin 7, paley x y ∨ paley y x ↔ x ≠ y) _ _

end Seven.NamedQuery.BoundaryMasks
