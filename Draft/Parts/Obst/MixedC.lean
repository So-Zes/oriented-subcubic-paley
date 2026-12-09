module

public import Draft.Parts.Obst.MixedB

@[expose] public section

/-!
# The cubic graph with inequalities: cuts and minimality

* `Least.mixed_three`: a nontrivial cut of R ∪ D has at least three arcs (lift the set to A by adding the pass
  vertices whose first end is in it; the cut of the lift maps injectively into the cut).
* `Least.mixMin`: all properties together.
-/
namespace Seven.Obst
open Seven

variable {A : Finset (ℕ × ℕ)}

section
variable (L : Least A)
include L

/-- the arc of R ∪ D that replaces an arc of A -/
noncomputable def repl (A : Finset (ℕ × ℕ)) (e : ℕ × ℕ) : ℕ × ℕ :=
  if e.1 ∈ twos A then ends A e.1 else if e.2 ∈ twos A then ends A e.2 else e

theorem Least.mixed_three : ∀ X ⊆ supp (del A (twos A) ∪ pairs A), X.Nonempty →
    X ≠ supp (del A (twos A) ∪ pairs A) → 3 ≤ (cut (del A (twos A) ∪ pairs A) X).card := by
  intro X hX hn hne
  classical
  set Z := twos A
  set B := del A Z ∪ pairs A
  have XZ : ∀ v ∈ X, v ∉ Z := fun v hv => (Finset.mem_sdiff.1 (L.supp_mixed (hX hv))).2
  have XA : ∀ v ∈ X, v ∈ supp A := fun v hv => (Finset.mem_sdiff.1 (L.supp_mixed (hX hv))).1
  let X' := X ∪ Z.filter fun z => (ends A z).1 ∈ X
  have memX' : ∀ v, v ∈ X' ↔ (v ∉ Z ∧ v ∈ X) ∨ (v ∈ Z ∧ (ends A v).1 ∈ X) := by
    intro v
    simp only [X', Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h)
      · exact Or.inl ⟨XZ v h, h⟩
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h.2
      · exact Or.inr h
  -- the cut of the lift is at least three
  have big : 3 ≤ (cut A X').card := by
    obtain ⟨x, hx⟩ := hn
    obtain ⟨v, hv, hvX⟩ : ∃ v ∈ supp B, v ∉ X := by
      by_contra h; push Not at h; exact hne (Finset.Subset.antisymm hX h)
    have vZ : v ∉ Z := (Finset.mem_sdiff.1 (L.supp_mixed hv)).2
    have vA : v ∈ supp A := (Finset.mem_sdiff.1 (L.supp_mixed hv)).1
    have vX' : v ∉ X' := by rw [memX']; tauto
    have xX' : x ∈ X' := by rw [memX']; exact Or.inl ⟨XZ x hx, hx⟩
    have two := L.bridge (X := X') ⟨x, XA x hx, xX'⟩ ⟨v, vA, vX'⟩
    by_contra c
    have c2 : (cut A X').card = 2 := by omega
    have sub : X' ∩ supp A ⊆ supp A := Finset.inter_subset_right
    have cutI : (cut A (X' ∩ supp A)).card = 2 := by rw [cut_inter_supp]; exact c2
    by_cases h1 : 2 ≤ (X' ∩ supp A).card
    · by_cases h2 : 2 ≤ (supp A \ (X' ∩ supp A)).card
      · exact L.two_cut sub h1 h2 cutI
      · -- the complement is the single vertex v
        have : supp A \ (X' ∩ supp A) = {v} := by
          apply Finset.eq_singleton_iff_unique_mem.2
          refine ⟨by simp [vA, vX'], fun w hw => ?_⟩
          have := Finset.card_le_one.1 (by omega) w hw v (by simp [vA, vX'])
          exact this
        have e := congrArg Finset.card (cut_compl (A := A) (X := X' ∩ supp A))
        rw [this, cut_singleton L.ori] at e
        have d3 : deg A v = 3 := by
          rcases L.deg_two_le vA with h | h
          · exact absurd (mem_twos.2 ⟨vA, h⟩) vZ
          · exact h
        omega
    · have : X' ∩ supp A = {x} := by
        apply Finset.eq_singleton_iff_unique_mem.2
        refine ⟨by simp [XA x hx, xX'], fun w hw => ?_⟩
        exact Finset.card_le_one.1 (by omega) w hw x (by simp [XA x hx, xX'])
      rw [this, cut_singleton L.ori] at cutI
      have d3 : deg A x = 3 := by
        rcases L.deg_two_le (XA x hx) with h | h
        · exact absurd (mem_twos.2 ⟨XA x hx, h⟩) (XZ x hx)
        · exact h
      omega
  -- the cut of the lift maps injectively into the cut of X
  have maps : ∀ e ∈ cut A X', repl A e ∈ cut B X := by
    intro e he
    obtain ⟨hA, hc⟩ := mem_cut.1 he
    obtain ⟨a, b⟩ := e
    simp only at hc
    rw [memX', memX'] at hc
    by_cases h1 : a ∈ Z
    · rcases L.arc_at_two h1 hA (Or.inl rfl) with h | h
      · exact absurd (show (ends A a).1 ∈ Z by rw [← (Prod.mk.inj h).1]; exact h1) (L.ends_not_two h1).1
      · have hb := (Prod.mk.inj h).2
        have wZ : b ∉ Z := by rw [hb]; exact (L.ends_not_two h1).2
        rw [show repl A (a, b) = ends A a from ite_eq_left h1]
        refine mem_cut.2 ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem (ends A) h1 : ends A a ∈ pairs A), ?_⟩
        rw [← hb]
        tauto
    by_cases h2 : b ∈ Z
    · rcases L.arc_at_two h2 hA (Or.inr rfl) with h | h
      · exfalso; apply hc
        rw [← (Prod.mk.inj h).1]
        tauto
      · exact absurd (show (ends A b).2 ∈ Z by rw [← (Prod.mk.inj h).2]; exact h2) (L.ends_not_two h2).2
    · rw [show repl A (a, b) = (a, b) from (ite_eq_right h1).trans (ite_eq_right h2)]
      refine mem_cut.2 ⟨Finset.mem_union_left _ (mem_del.2 ⟨hA, h1, h2⟩), ?_⟩
      show ¬(a ∈ X ↔ b ∈ X)
      tauto
  have inj : Set.InjOn (repl A) (cut A X' : Set (ℕ × ℕ)) := by
    intro e he e' he' eq
    have hA := (mem_cut.1 he).1
    have hA' := (mem_cut.1 he').1
    have norm : ∀ d ∈ cut A X', (d.1 ∈ Z ∧ d = (d.1, (ends A d.1).2) ∧ repl A d = ends A d.1) ∨
        (d.1 ∉ Z ∧ d.2 ∉ Z ∧ repl A d = d) := by
      intro d hd
      obtain ⟨dA, dc⟩ := mem_cut.1 hd
      obtain ⟨a, b⟩ := d
      simp only at dc
      by_cases h1 : a ∈ Z
      · rcases L.arc_at_two h1 dA (Or.inl rfl) with h | h
        · exact absurd (show (ends A a).1 ∈ Z by rw [← (Prod.mk.inj h).1]; exact h1) (L.ends_not_two h1).1
        · exact Or.inl ⟨h1, h, ite_eq_left h1⟩
      · by_cases h2 : b ∈ Z
        · rcases L.arc_at_two h2 dA (Or.inr rfl) with h | h
          · exfalso; apply dc; rw [memX', memX', ← (Prod.mk.inj h).1]; tauto
          · exact absurd (show (ends A b).2 ∈ Z by rw [← (Prod.mk.inj h).2]; exact h2) (L.ends_not_two h2).2
        · exact Or.inr ⟨h1, h2, (ite_eq_right h1).trans (ite_eq_right h2)⟩
    rcases norm e he with ⟨z1, n1, r1⟩ | ⟨a1, b1, r1⟩ <;> rcases norm e' he' with ⟨z2, n2, r2⟩ | ⟨a2, b2, r2⟩
    · rw [r1, r2] at eq
      have := L.ends_injOn z1 z2 eq
      rw [n1, n2, this]
    · rw [r1, r2] at eq
      exact absurd (eq ▸ mem_del.2 ⟨hA', a2, b2⟩) (L.pair_not_R (Finset.mem_image_of_mem _ z1)).1
    · rw [r1, r2] at eq
      exact absurd (eq.symm ▸ mem_del.2 ⟨hA, a1, b1⟩) (L.pair_not_R (Finset.mem_image_of_mem _ z2)).1
    · rw [r1, r2] at eq; exact eq
  have := Finset.card_le_card_of_injOn (repl A) maps inj
  omega

theorem Least.mixed_minR : ∀ e ∈ del A (twos A), Mix ((del A (twos A)).erase e) (pairs A) := by
  intro e he
  obtain ⟨eA, e1, e2⟩ := mem_del.1 he
  obtain ⟨f, hf⟩ := L.proper (A.erase e) (Finset.erase_subset _ _) (ne_of_mem_not_mem eA (by simp))
  refine ⟨f, hf.mono ?_, fun d hd => ?_⟩
  · intro x hx; rw [Finset.mem_erase] at hx ⊢; exact ⟨hx.1, (mem_del.1 hx.2).1⟩
  · obtain ⟨z, hz, rfl⟩ := pairs_mem hd
    have P := L.ends_spec (mem_twos.1 hz).2
    refine mix_of_qmap hf (Finset.mem_erase.2 ⟨?_, P.2.1⟩)
      (Finset.mem_erase.2 ⟨?_, P.2.2.1⟩)
    · rintro rfl; exact e2 hz
    · rintro rfl; exact e1 hz

theorem Least.mixed_minD : ∀ d ∈ pairs A, Mix (del A (twos A)) ((pairs A).erase d) := by
  intro d hd
  obtain ⟨z, hz, rfl⟩ := pairs_mem hd
  have P := L.ends_spec (mem_twos.1 hz).2
  obtain ⟨f, hf⟩ := L.proper (A.erase ((ends A z).1, z)) (Finset.erase_subset _ _)
    (ne_of_mem_not_mem P.2.1 (by simp))
  refine ⟨f, hf.mono ?_, fun d' hd' => ?_⟩
  · intro x hx
    obtain ⟨xA, x1, x2⟩ := mem_del.1 hx
    refine Finset.mem_erase.2 ⟨?_, xA⟩
    rintro rfl; exact x2 hz
  · obtain ⟨ne, hd'⟩ := Finset.mem_erase.1 hd'
    obtain ⟨z', hz', rfl⟩ := pairs_mem hd'
    have P' := L.ends_spec (mem_twos.1 hz').2
    have zz : z' ≠ z := by rintro rfl; exact ne rfl
    refine mix_of_qmap hf (Finset.mem_erase.2 ⟨?_, P'.2.1⟩)
      (Finset.mem_erase.2 ⟨?_, P'.2.2.1⟩)
    · intro e; simp only [Prod.mk.injEq] at e; exact zz e.2
    · intro e; simp only [Prod.mk.injEq] at e
      exact (L.ends_not_two hz).1 (e.1 ▸ hz')

theorem Least.mixMin : MixMin (del A (twos A)) (pairs A) :=
  ⟨L.mixed_oriented, L.mixed_cubic, L.mixed_three,
    by rw [Finset.disjoint_right]; intro d hd; exact (L.pair_not_R hd).1,
    L.not_mix, L.mixed_minR, L.mixed_minD⟩

end
end Seven.Obst
