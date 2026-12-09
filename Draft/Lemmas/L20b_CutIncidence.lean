module

public import Draft.Lemmas.L20_SparseInstance

@[expose] public section

namespace Seven

/-- Each internal arc uses two of the shore's incidences and each crossing uses one. -/
theorem cut_incidences {V : Type*} [DecidableEq V] (es : List (V × V)) (s : Finset V) :
    (∑ v ∈ s, arcDegree es v) = 2 * insideCount es s + (crossingEdges es s).length := by
  induction es with
  | nil => simp [arcDegree, insideCount, crossingEdges]
  | cons e es ih =>
    obtain ⟨a, b⟩ := e
    have step (v : V) : arcDegree ((a, b) :: es) v =
        arcDegree es v + (if a = v then 1 else 0) + (if b = v then 1 else 0) := by
      simp only [arcDegree, List.countP_cons, decide_eq_true_eq]
      omega
    simp_rw [step]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ih]
    by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;>
      simp [insideCount, crossingEdges, *] <;> omega

end Seven
