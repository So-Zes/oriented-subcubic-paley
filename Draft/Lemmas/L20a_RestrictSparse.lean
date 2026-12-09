module

public import Draft.Lemmas.L20_SparseInstance

@[expose] public section

namespace Seven

def restrictArcs {V : Type*} [DecidableEq V] (es : List (V × V)) (s : Finset V) :=
  es.filter fun e => decide (e.1 ∈ s ∧ e.2 ∈ s)

/-- Restricting the vertices and keeping precisely their internal arcs preserves sparsity. -/
theorem sparse_restriction {V : Type*} [DecidableEq V] (G : SparseInstance V)
    (s : Finset V) (hs : s ⊆ G.vertices) :
    ∃ H : SparseInstance V, H.vertices = s ∧ H.arcs = restrictArcs G.arcs s := by
  let es := restrictArcs G.arcs s
  have hsub : es.Sublist G.arcs := List.filter_sublist
  refine ⟨⟨s, es, ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro e he
    exact of_decide_eq_true (List.mem_filter.mp he).2
  · intro v
    exact (Nat.add_le_add hsub.countP_le hsub.countP_le).trans (G.degree_le v)
  · intro t ht hne
    have equal : insideCount es t = insideCount G.arcs t := by
      unfold insideCount es restrictArcs
      rw [List.countP_filter]
      apply List.countP_congr
      intro e _
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨And.left, fun h => ⟨h, ht h.1, ht h.2⟩⟩
    simpa only [cutDeficit, equal] using G.sparse t (ht.trans hs) hne

end Seven
