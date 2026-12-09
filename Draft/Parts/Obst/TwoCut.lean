module

public import Draft.Parts.Obst.Min

@[expose] public section

/-!
# Two-edge cuts of the least graph

`Least.two_cut`: if a cut of the least graph has two arcs, one of its sides has at most one vertex.
Otherwise both sides force equal labels on the ends of the two arcs (else the maps fit, `maps_of_two_cut`),
the arcs have opposite senses, and `Least.side` on both sides with `join` and `chain` gives a member of the list.
-/
namespace Seven.Obst
open Seven

variable {A : Finset (ℕ × ℕ)}

theorem Least.two_cut (L : Least A) {X : Finset ℕ} (hX : X ⊆ supp A) (h2 : 2 ≤ X.card)
    (h2' : 2 ≤ (supp A \ X).card) (hc : (cut A X).card = 2) : False := by
  obtain ⟨e1, e2, ne12, he⟩ := Finset.card_eq_two.1 hc
  obtain ⟨s, x, y, hx, hy, rfl⟩ := cut_side (he ▸ Finset.mem_insert_self _ _ : e1 ∈ cut A X)
  obtain ⟨t, x', y', hx', hy', rfl⟩ := cut_side (he ▸ by simp : e2 ∈ cut A X)
  have m1 : sa s x y ∈ A := (mem_cut.1 (he ▸ Finset.mem_insert_self _ _ : sa s x y ∈ cut A X)).1
  have m2 : sa t x' y' ∈ A := (mem_cut.1 (he ▸ by simp : sa t x' y' ∈ cut A X)).1
  have desc : ∀ u ∈ X, ∀ w, w ∉ X → ∀ r, SArc A r u w → (r = s ∧ u = x ∧ w = y) ∨ (r = t ∧ u = x' ∧ w = y') := by
    intro u hu w hw r hr
    have := sa_mem_cut (sarc_iff_sa.1 hr) hu hw
    rw [he] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e | e
    · exact Or.inl (sa_inj hu hw hx hy e)
    · exact Or.inr (sa_inj hu hw hx' hy' e)
  have Y_eq : supp A \ X ⊆ supp A := Finset.sdiff_subset
  have cY : (cut A (supp A \ X)).card = 2 := by rw [cut_compl]; exact hc
  -- the two ends on each side are different
  have hxx : x ≠ x' := by
    rintro rfl
    have hyy : y ≠ y' := by
      rintro rfl
      by_cases st : s = t
      · subst st; exact ne12 rfl
      · cases s <;> cases t <;> simp_all [sa] <;> exact L.ori _ _ m1 m2
    exact L.no_double hX h2 hc hx hy hy' hyy (sa_nb m1) (sa_nb m2)
  have hyy : y ≠ y' := by
    rintro rfl
    have hyY : y ∈ supp A \ X := Finset.mem_sdiff.2 ⟨by
      cases s
      · exact left_mem_supp m1
      · exact right_mem_supp m1, hy⟩
    exact L.no_double Y_eq h2' cY hyY (by simp [hx]) (by simp [hx']) hxx (sa_nb m1).symm (sa_nb m2).symm
  -- maps of the two sides
  have nI : inside A X ≠ A := ne_of_mem_not_mem m1 (fun m => hy (by
    have := (mem_inside.1 m).2; cases s <;> simp [sa] at this <;> tauto))
  have nD : del A X ≠ A := ne_of_mem_not_mem m1 (fun m => by
    have := (mem_del.1 m).2; cases s <;> simp [sa] at this <;> tauto)
  obtain ⟨g0, hg0⟩ := L.proper _ inside_subset nI
  obtain ⟨f0, hf0⟩ := L.proper _ del_subset nD
  have eqg : ∀ g, QMap (inside A X) g → g x = g x' := by
    intro g hg; by_contra n; exact L.nomap (maps_of_two_cut hg hf0 desc (Or.inl n))
  have st : s ≠ t := fun e => L.nomap (maps_of_two_cut hg0 hf0 desc (Or.inr (Or.inl e)))
  have eqf : ∀ f, QMap (del A X) f → f y = f y' := by
    intro f hf; by_contra n; exact L.nomap (maps_of_two_cut hg0 hf desc (Or.inr (Or.inr n)))
  have yS : y ∈ supp A := by cases s; exact left_mem_supp m1; exact right_mem_supp m1
  have y'S : y' ∈ supp A := by cases t; exact left_mem_supp m2; exact right_mem_supp m2
  have cardA : (supp A).card = X.card + (supp A \ X).card := by
    rw [Finset.card_sdiff_of_subset hX]; have := Finset.card_le_card hX; omega
  -- degrees at the ends
  have dx : ∀ u w, u ∈ X → w ∉ X → Nb A u w → deg (inside A X) u ≤ 2 := by
    intro u w hu hw n
    rw [inside_eq_del]
    have := deg_del_lt L.ori (X := supp A \ X) (by simp [hu]) (Finset.mem_sdiff.2 ⟨n.right_mem, hw⟩) n
    have := L.sub u; omega
  have dy : ∀ u w, u ∈ X → w ∉ X → Nb A u w → deg (del A X) w ≤ 2 := by
    intro u w hu hw n
    have := deg_del_lt L.ori hw hu n.symm
    have := L.sub w; omega
  obtain ⟨F1, s1, f1⟩ := L.side inside_subset (fun v hv => (Finset.mem_inter.1 (supp_inside hv)).2) hx hx'
    (dx _ _ hx hy (sa_nb m1)) (dx _ _ hx' hy' (sa_nb m2)) hxx (by omega) eqg
  obtain ⟨F2, s2, f2⟩ := L.side (X := supp A \ X) del_subset supp_del (Finset.mem_sdiff.2 ⟨yS, hy⟩)
    (Finset.mem_sdiff.2 ⟨y'S, hy'⟩) (dy _ _ hx hy (sa_nb m1)) (dy _ _ hx' hy' (sa_nb m2)) hyy (by omega) eqf
  have sF1 : supp F1 ⊆ X := fun v hv => (Finset.mem_inter.1 (supp_inside (supp_mono s1 hv))).2
  have sF2 : supp F2 ⊆ supp A \ X := fun v hv => supp_del (supp_mono s2 hv)
  have nF1 : ∀ v ∉ X, v ∉ supp F1 := fun v hv m => hv (sF1 m)
  have nF2 : ∀ v ∈ X, v ∉ supp F2 := fun v hv m => (Finset.mem_sdiff.1 (sF2 m)).2 hv
  have inter : ∀ B : Finset (ℕ × ℕ), supp B ⊆ insert x (insert x' (supp F1)) ∪ {y, y'} →
      y ∈ supp B → y' ∈ supp B → supp B ∩ supp F2 = {y, y'} := by
    intro B hB hyB hy'B
    ext v
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨m, mF⟩
      have := hB m
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with ((rfl | rfl | m) | rfl | rfl)
      · exact absurd mF (nF2 _ hx)
      · exact absurd mF (nF2 _ hx')
      · exact absurd mF (nF2 _ (sF1 m))
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hyB, f2.left_mem⟩
      · exact ⟨hy'B, f2.right_mem⟩
  cases s <;> cases t
  · exact st rfl
  · -- arcs y → x and x' → y'
    have j := Forces.join (Forces.swap f1) (nF1 _ hy') (nF1 _ hy) hyy.symm
    have ob := Obstruction.chain j (Forces.swap f2) (by
      rw [inter _ ?_ (by simp) (by simp), Finset.pair_comm]
      intro v hv; simp at hv ⊢; tauto)
    apply L.free _ ?_ ob
    intro e he
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with (m | rfl | rfl) | m
    · exact (mem_inside.1 (s1 m)).1
    · exact m2
    · exact m1
    · exact del_subset (s2 m)
  · -- arcs x → y and y' → x'
    have j := Forces.join f1 (nF1 _ hy) (nF1 _ hy') hyy
    have ob := Obstruction.chain j f2 (by
      rw [inter _ ?_ (by simp) (by simp)]
      intro v hv; simp at hv ⊢; tauto)
    apply L.free _ ?_ ob
    intro e he
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with (m | rfl | rfl) | m
    · exact (mem_inside.1 (s1 m)).1
    · exact m1
    · exact m2
    · exact del_subset (s2 m)
  · exact st rfl

end Seven.Obst
