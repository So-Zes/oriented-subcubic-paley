module

public import Draft.Lemmas.L20a_RestrictSparse
public import Draft.Lemmas.L20b_CutIncidence
public import Draft.Lemmas.L23_SparsePaley
public import Draft.Lemmas.L24_RelationArcs

@[expose] public section

namespace Seven

/-- Every proper induced subgraph of a three-edge-connected cubic orientation
maps to the Paley seven-tournament. This includes deleting any one vertex. -/
theorem cubic_shore_paley {n : ℕ} (D : Fin n → Fin n → Prop) (asym : IsAsymmetric D)
    (degree : ∀ v, valency D v = 3)
    (cuts : ∀ s : Finset (Fin n), s ⊂ Finset.univ → s.Nonempty →
      3 ≤ (crossingEdges (relationArcs D) s).length)
    (t : Finset (Fin n)) (proper : t ⊂ Finset.univ) :
    ∃ f : Fin n → Fin 7, ∀ u ∈ t, ∀ v ∈ t, D u v → paley (f u) (f v) := by
  classical
  let es := relationArcs D
  obtain ⟨members,inc⟩ := relation_arcs D asym
  have regular (v : Fin n) : arcDegree es v = 3 := (inc v).trans (degree v)
  let restricted := restrictArcs es t
  have sub : restricted.Sublist es := List.filter_sublist
  have ends (e : Fin n × Fin n) (he : e ∈ restricted) :=
    (show e.1 ∈ t ∧ e.2 ∈ t from of_decide_eq_true (List.mem_filter.mp he).2)
  have bound (v : Fin n) : arcDegree restricted v ≤ 3 := by
    rw [← regular v]
    exact Nat.add_le_add sub.countP_le sub.countP_le
  have sparse : sparseOn restricted t := by
    intro s hs hne
    have cut := cuts s (Finset.ssubset_of_subset_of_ssubset hs proper) hne
    have count := cut_incidences es s
    have counted : s.card * 3 = 2 * insideCount es s + (crossingEdges es s).length := by
      simpa [regular] using count
    have equal : insideCount restricted s = insideCount es s := by
      unfold insideCount restricted restrictArcs
      rw [List.countP_filter]
      apply List.countP_congr
      intro e _
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨And.left, fun h => ⟨h,hs h.1,hs h.2⟩⟩
    rw [cutDeficit,equal]
    change 3 ≤ (crossingEdges es s).length at cut
    omega
  obtain ⟨f,hf⟩ := sparse_paley (⟨t,restricted,ends,bound,sparse⟩ : SparseInstance (Fin n))
  refine ⟨f,fun u hu v hv arc => hf (u,v) ?_⟩
  exact List.mem_filter.mpr ⟨(members u v).mpr arc,by simpa using And.intro hu hv⟩

end Seven
