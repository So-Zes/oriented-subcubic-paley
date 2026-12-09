module

public import Draft.Lemmas.L20b_CutIncidence

@[expose] public section

namespace Seven

/-- A nonempty sparse instance has a vertex using at most two incidences. -/
theorem sparse_low_vertex {V : Type*} [DecidableEq V] (G : SparseInstance V)
    (hne : G.vertices.Nonempty) : ∃ v ∈ G.vertices, arcDegree G.arcs v ≤ 2 := by
  by_contra! all
  have lo : (∑ _v ∈ G.vertices, 3) ≤ ∑ v ∈ G.vertices, arcDegree G.arcs v :=
    Finset.sum_le_sum fun v hv => all v hv
  have noCross : crossingEdges G.arcs G.vertices = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    obtain ⟨ha,hb⟩ := G.ends e he
    simp [ha,hb]
  have count := cut_incidences G.arcs G.vertices
  rw [noCross] at count
  have sp := G.sparse G.vertices Finset.Subset.rfl hne
  unfold cutDeficit at sp
  simp at count lo
  omega

end Seven
