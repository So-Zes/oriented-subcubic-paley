module

public import Draft.Lemmas.L20_SparseInstance

@[expose] public section

namespace Seven

variable {V : Type*} [DecidableEq V]

theorem degree_contract (es : List (V × V)) (s : Finset V) (z v : V) (hz : z ∈ s)
    (direction : V × V → Bool) :
    arcDegree (es.filterMap (contractArc s z direction)) v =
      if v = z then (crossingEdges es s).length else if v ∈ s then 0 else arcDegree es v := by
  induction es with
  | nil => simp [arcDegree, crossingEdges]
  | cons e es ih =>
    obtain ⟨a, b⟩ := e
    have step (x y : V) (as : List (V × V)) : arcDegree ((x, y) :: as) v =
        arcDegree as v + (if x = v then 1 else 0) + (if y = v then 1 else 0) := by
      simp only [arcDegree, List.countP_cons, decide_eq_true_eq]
      omega
    by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;>
      by_cases hvz : v = z <;> by_cases hv : v ∈ s <;>
      cases hd : direction (a,b) <;>
      simp_all [contractArc, outerPort, crossingEdges] <;>
      grind

end Seven
