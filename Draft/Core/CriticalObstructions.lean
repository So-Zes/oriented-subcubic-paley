module

public import Draft.Core.HalfGrammar
public import Draft.Core.SporadicPunctures
public import Draft.Core.PinEffectiveness

@[expose] public section

/-!
# Every listed obstruction is arc-minimal

Removing a single arc leaves a mappable graph, so an obstruction has no
proper obstruction subgraph. Its own arcs therefore automatically hit
every obstruction it contains in the effectiveness test.
-/

namespace Seven

open Finset

theorem Obstruction.maps_erase {A : ArcPin.ArcSet} (h : Obstruction A) {e : ℕ × ℕ}
    (he : e ∈ A) : Maps (A.erase e) := by
  cases h with
  | chain left right join => exact HalfProfiles.chain_erase_maps left right join he
  | sporadic l hl g hg => exact SporadicPunctures.maps_erased hl g hg false he
  | sporadicRev l hl g hg => exact SporadicPunctures.maps_erased hl g hg true he

theorem Obstruction.maps_proper {A B : ArcPin.ArcSet} (h : Obstruction A) (less : B ⊂ A) : Maps B := by
  obtain ⟨e,he,out⟩ := exists_of_ssubset less
  apply (h.maps_erase he).mono
  exact subset_erase.2 ⟨less.subset,out⟩

/-- The containment part of Lemma 3.2, with no minimal-order assumption. -/
theorem Obstruction.eq_of_subset {A B : ArcPin.ArcSet} (h : Obstruction A) (small : Obstruction B)
    (sub : B ⊆ A) (noMap : Stmt.ObstructionNoMap) : B = A := by
  by_contra ne
  exact noMap B small (h.maps_proper (lt_of_le_of_ne sub ne))

/-- A converted run belonging to a single obstruction always makes it mappable. -/
theorem ArcPin.effective_run {A : ArcPin.ArcSet} (p : ArcPin) (h : Obstruction A) (use : p.old ∈ A)
    (run : p.fromLeft = p.fromRight) : p.Effective A := by
  simpa [Effective,run] using h.maps_erase use

/-- At a single obstruction cluster the only remaining pin test is the
alignment of the two common neighbours of its old endpoints. -/
theorem CoreFailure.effective_obstruction {n G} (h : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (pivot : BetaPivot) (noMap : Stmt.ObstructionNoMap)
    {C : ArcPin.ArcSet} (bad : Obstruction C) (p : ArcPin) (use : p.old ∈ C)
    (fresh : p.middle ∉ supp C) (o : Oriented (p.expand C)) (d : Subcubic (p.expand C))
    (small : (supp (p.expand C)).card < (supp G).card)
    (allowed : p.fromLeft ≠ p.fromRight → ¬ DoubleAligned (C.erase p.old) p.left p.right) :
    p.Effective C := by
  apply h.effective_of_no_doubleAligned theoremS pivot p C use fresh o d small _ allowed
  intro S sub ob
  exact (bad.eq_of_subset ob sub noMap).symm ▸ use

end Seven
