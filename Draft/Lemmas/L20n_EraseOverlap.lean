module

public import Draft.Lemmas.L20_SparseInstance

@[expose] public section

namespace Seven

/-- When two sets meet at y alone, erasing y consumes at most its total degree
in the sum of the internal edge counts of the two sets. -/
theorem erase_overlap_deficit {V : Type*} [DecidableEq V] (es : List (V × V))
    (s t : Finset V) (y : V) (hy : s ∩ t = {y}) :
    cutDeficit es (s.erase y) + cutDeficit es (t.erase y) ≤
      cutDeficit es s + cutDeficit es t - 6 + 2 * (arcDegree es y : ℤ) := by
  have mem : y ∈ s ∩ t := by rw [hy]; exact Finset.mem_singleton_self _
  have cs := Finset.card_erase_add_one (Finset.mem_inter.mp mem).1
  have ct := Finset.card_erase_add_one (Finset.mem_inter.mp mem).2
  have common {v : V} (hs : v ∈ s) (ht : v ∈ t) : v = y := by
    have h := Finset.mem_inter.mpr ⟨hs,ht⟩
    rwa [hy, Finset.mem_singleton] at h
  have bound : insideCount es s + insideCount es t ≤
      insideCount es (s.erase y) + insideCount es (t.erase y) + arcDegree es y := by
    induction es with
    | nil => simp [insideCount,arcDegree]
    | cons e es ih =>
      obtain ⟨a,b⟩ := e
      have point (u : Finset V) := (show insideCount ((a,b) :: es) u =
          insideCount es u + (if a ∈ u ∧ b ∈ u then 1 else 0) by
        by_cases h : a ∈ u ∧ b ∈ u <;> simp [insideCount,h])
      have deg : arcDegree ((a,b) :: es) y =
          arcDegree es y + (if a = y then 1 else 0) + (if b = y then 1 else 0) := by
        by_cases h : a = y <;> by_cases k : b = y <;> simp [arcDegree,h,k] <;> omega
      rw [point,point,point,point,deg]
      by_cases aa : a = y <;> by_cases bb : b = y
      · subst a; subst b
        simp [Finset.mem_inter.mp mem]
        omega
      · subst a
        by_cases bs : b ∈ s <;> by_cases bt : b ∈ t <;>
          simp_all only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, and_false,
            and_true, ite_false, ite_true,
            not_false_eq_true] <;> grind
      · subst b
        by_cases as : a ∈ s <;> by_cases at' : a ∈ t <;>
          simp_all only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, and_false,
            and_true, ite_false, ite_true,
            not_false_eq_true] <;> grind
      · simp [aa,bb]
        omega
  unfold cutDeficit
  omega

end Seven
