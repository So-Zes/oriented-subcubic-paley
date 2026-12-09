module

public import Draft.Spec

@[expose] public section

namespace Seven

/-- A tournament on the palette, including unused colours. -/
def LabelTournament {k : ℕ} (T : Fin k → Fin k → Prop) : Prop :=
  IsAsymmetric T ∧ ∀ i j, i ≠ j → T i j ∨ T j i

/-- The orientation on all pairs used by a labelling extends to a tournament. -/
theorem labelling_iff_tournament {n k : ℕ} {D : Fin n → Fin n → Prop} {c : Fin n → Fin k} :
    IsDirectedLabelling D c ↔ ∃ T, LabelTournament T ∧ ∀ u v, D u v → T (c u) (c v) := by
  classical
  constructor
  · intro h
    let R (i j : Fin k) : Prop := ∃ u v, D u v ∧ c u = i ∧ c v = j
    have asymm : IsAsymmetric R := by
      rintro _ _ ⟨u, v, huv, rfl, rfl⟩ ⟨x, y, hxy, hx, hy⟩
      exact h.2 u v x y huv hxy hy.symm hx.symm
    let T (i j : Fin k) : Prop := R i j ∨ (i < j ∧ ¬R j i)
    refine ⟨T, ⟨?_, ?_⟩, ?_⟩
    · intro i j hij hji
      rcases hij with hij | ⟨lt, hn⟩ <;> rcases hji with hji | ⟨gt, hm⟩
      · exact asymm i j hij hji
      · exact hm hij
      · exact hn hji
      · exact (lt_asymm lt) gt
    · intro i j hne
      by_cases hij : R i j
      · exact Or.inl (Or.inl hij)
      by_cases hji : R j i
      · exact Or.inr (Or.inl hji)
      rcases lt_or_gt_of_ne hne with lt | gt
      · exact Or.inl (Or.inr ⟨lt, hji⟩)
      · exact Or.inr (Or.inr ⟨gt, hij⟩)
    · intro u v huv
      exact Or.inl ⟨u, v, huv, rfl, rfl⟩
  · rintro ⟨T, ht, hm⟩
    constructor
    · intro u v huv eq
      have loop := hm u v huv
      rw [eq] at loop
      exact ht.1 _ _ loop loop
    · intro u v x y huv hxy e₁ e₂
      have reverse := hm x y hxy
      rw [← e₁, ← e₂] at reverse
      exact ht.1 _ _ (hm u v huv) reverse

end Seven
