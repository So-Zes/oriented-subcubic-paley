module

public import Draft.Lemmas.L20_SparseInstance

@[expose] public section

namespace Seven

/-- Expanding the representative adds exactly the internal arcs of its shore. -/
theorem inside_contract {V : Type*} [DecidableEq V] (es : List (V × V))
    (s t : Finset V) (z : V) (hz : z ∈ s) (sep : ∀ v ∈ t, v ∈ s → v = z)
    (direction : V × V → Bool) :
    insideCount es (if z ∈ t then t.erase z ∪ s else t) =
      insideCount (es.filterMap (contractArc s z direction)) t +
        (if z ∈ t then insideCount es s else 0) := by
  let u := if z ∈ t then t.erase z ∪ s else t
  have member (x : V) : x ∈ u ↔ if x ∈ s then z ∈ t else x ∈ t := by
    have hx := sep x
    by_cases hzt : z ∈ t <;> by_cases hxs : x ∈ s <;> simp_all [u] <;> grind
  change insideCount es u = _
  induction es with
  | nil => simp [insideCount]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    have step (x y : V) (as : List (V × V)) (w : Finset V) :
        insideCount ((x,y) :: as) w =
          insideCount as w + (if x ∈ w ∧ y ∈ w then 1 else 0) := by
      simp [insideCount, List.countP_cons]
    rw [step, ih]
    simp only [member]
    by_cases hzt : z ∈ t <;> by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;>
      cases hd : direction (a,b) <;>
      simp [contractArc, outerPort, step, hzt, ha, hb, hd] <;> omega

end Seven
