module

public import Draft.Lemmas.L18_CutDeficit

@[expose] public section

namespace Seven

/-- In a primitive sparse graph, two four-incidence sets blocking the two crossed
pairings intersect only at their shared port whenever their union has deficit at least five. -/
theorem sparse_crossing {V : Type*} [DecidableEq V] (edges : List (V × V))
    {vertices s t : Finset V} {y : V} (sp : sparseOn edges vertices)
    (primitive : ∀ u : Finset V, u ⊂ vertices → cutDeficit edges u = 3 → u.card = 1)
    (hs : s ⊂ vertices) (hys : y ∈ s) (hyt : y ∈ t)
    (cs : cutDeficit edges s = 4) (ct : cutDeficit edges t = 4)
    (u5 : 5 ≤ cutDeficit edges (s ∪ t)) :
    cutDeficit edges (s ∪ t) = 5 ∧ s ∩ t = {y} := by
  have hy : y ∈ s ∩ t := Finset.mem_inter.mpr ⟨hys, hyt⟩
  have hi : s ∩ t ⊂ vertices :=
    Finset.ssubset_of_subset_of_ssubset Finset.inter_subset_left hs
  have h3 := sp _ hi.subset ⟨y, hy⟩
  have hsub := deficit_submodular edges s t
  have heq : cutDeficit edges (s ∩ t) = 3 := by omega
  refine ⟨by omega, ?_⟩
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (primitive _ hi heq)
  rw [hz] at hy ⊢
  rw [Finset.mem_singleton.mp hy]

end Seven
