module

public import Draft.Lemmas.L20g_VertexSplit

@[expose] public section

namespace Seven

/-- Restore a removed vertex when its signed neighbours admit the selected colour. -/
theorem split_update {V : Type*} [DecidableEq V] {G : SparseInstance V} {v : V}
    (R : VertexSplit G v) (f : V → Fin 7) (c : Fin 7)
    (hf : ∀ e ∈ R.rest.arcs, paley (f e.1) (f e.2))
    (fits : ∀ p ∈ R.ports, incident p.1 (f p.2) c) :
    ∀ e ∈ G.arcs, paley (Function.update f v c e.1) (Function.update f v c e.2) := by
  intro e h
  rcases List.mem_append.mp (R.permutation.mem_iff.mp h) with hp | hr
  · obtain ⟨⟨b,w⟩,hw,rfl⟩ := List.mem_map.mp hp
    have hm := R.endpoints _ hw
    rw [R.vertexSet] at hm
    have ne := (Finset.mem_erase.mp hm).1
    have use := fits _ hw
    cases b <;> simpa [vertexArc, incident, ne] using use
  · obtain ⟨ha,hb⟩ := R.rest.ends _ hr
    rw [R.vertexSet] at ha hb
    simpa only [Function.update_of_ne (Finset.mem_erase.mp ha).1,
      Function.update_of_ne (Finset.mem_erase.mp hb).1] using hf e hr

end Seven
