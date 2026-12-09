module

public import Draft.Parts.Obst.NeckAvoid
public import Draft.Lemmas.L16_PaleySpokes

@[expose] public section

/-!
# Contracting one side of a three-arc cut

Let A be a cubic least graph and X a side of a cut with three arcs, with at least two vertices on each side.

* `Least.one`: every vertex outside X has at most one neighbour in X.
* `Least.contract`: for a suitable orientation `s` of the three new arcs, the contraction `collapse A X z s` is
  cubic without small cuts, has smaller order and contains a member of the list.  A map of the contraction would
  give a map of A: take a map of the arcs inside X and the star of `paley_spokes` for its three port labels.
* `cub_cls'`: the three shapes of a cubic graph without small cuts that contains a member of the list.
-/
namespace Seven.Obst
open Seven

variable {A : Finset (ℕ × ℕ)}

theorem Least.one (L : Least A) (h0 : twos A = ∅) {X : Finset ℕ} (hX : X ⊆ supp A)
    (hY : X.card + 2 ≤ (supp A).card) (hc : (cut A X).card ≤ 3) :
    ∀ w, w ∉ X → (nbs A w ∩ X).card ≤ 1 := by
  intro w hw
  by_contra k
  push Not at k
  have wA : w ∈ supp A := by
    obtain ⟨x, hx⟩ : (nbs A w ∩ X).Nonempty := Finset.card_pos.1 (by omega)
    exact (mem_nbs.1 (Finset.mem_inter.1 hx).1).left_mem
  have ci := cut_insert L.ori hw
  rw [L.cubic h0 w wA] at ci
  have t := L.three h0 (insert w X) (Finset.insert_subset wA hX) (Finset.insert_nonempty _ _) (fun e => by
    have := congrArg Finset.card e
    rw [Finset.card_insert_of_notMem hw] at this
    omega)
  omega

theorem cub_cls' {B S : Finset (ℕ × ℕ)} (c : Cub B) (s : S ⊆ B) (h : Obstruction S) :
    (∃ a b c d : ℕ, [a, b, c, d].Nodup ∧ B = TT a b c d) ∨ Necklace B ∨
    (∃ l ∈ sporadic, ∃ g : Fin 8 → ℕ, Set.InjOn g ↑(supp l.toFinset) ∧
      (B = arcsOf g l ∨ B = arcsOf g (l.map Prod.swap))) := by
  rcases cub_cls c s h with ⟨P, Q, x, y, hP, hQ, d, rfl⟩ | h | h
  · exact Or.inl (fn_k4 c hP hQ d)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem Least.contract (L : Least A) (h0 : twos A = ∅) {X : Finset ℕ} (hX : X ⊆ supp A) (h2 : 2 ≤ X.card)
    (hY : X.card + 2 ≤ (supp A).card) (hc : (cut A X).card ≤ 3) {z : ℕ} (hz : z ∉ supp A) :
    ∃ s : ℕ → Bool, Cub (collapse A X z s) ∧ (supp (collapse A X z s)).card < (supp A).card ∧
      ∃ S ⊆ collapse A X z s, Obstruction S := by
  have o := L.ori
  have hne : X.Nonempty := Finset.card_pos.1 (by omega)
  have hne' : X ≠ supp A := fun e => by rw [e] at hY; omega
  have c3 : (cut A X).card = 3 := le_antisymm hc (L.three h0 X hX hne hne')
  have one := L.one h0 hX hY hc
  obtain ⟨e0, e1, e2, n01, n02, n12, ce⟩ := Finset.card_eq_three.1 c3
  have hn : (cut A X).Nonempty := ⟨e0, by rw [ce]; simp⟩
  obtain ⟨e, he⟩ : ∃ e : Fin 3 → ℕ × ℕ, e = ![e0, e1, e2] := ⟨_, rfl⟩
  have emem : ∀ i, e i ∈ cut A X := by
    intro i; rw [ce, he]; fin_cases i <;> simp
  have ecut : ∀ f ∈ cut A X, ∃ i, f = e i := by
    intro f hf
    rw [ce] at hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨0, by rw [he]; rfl⟩
    · exact ⟨1, by rw [he]; rfl⟩
    · exact ⟨2, by rw [he]; rfl⟩
  have einj : ∀ i j, e i = e j → i = j := by
    intro i j k
    rw [he] at k
    fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨x, hx⟩ : ∃ x : Fin 3 → ℕ, x = fun i => if (e i).1 ∈ X then (e i).1 else (e i).2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin 3 → ℕ, w = fun i => outer X (e i) := ⟨_, rfl⟩
  have xw : ∀ i, ((e i).1 ∈ X ∧ (e i).2 ∉ X ∧ x i = (e i).1 ∧ w i = (e i).2) ∨
      ((e i).1 ∉ X ∧ (e i).2 ∈ X ∧ x i = (e i).2 ∧ w i = (e i).1) := by
    intro i
    have c := (mem_cut.1 (emem i)).2
    rw [hx, hw]
    by_cases h1 : (e i).1 ∈ X
    · left; exact ⟨h1, by tauto, by simp [h1], by simp [outer, h1]⟩
    · right; exact ⟨h1, by tauto, by simp [h1], by simp [outer, h1]⟩
  have xX : ∀ i, x i ∈ X := fun i => by rcases xw i with ⟨h, -, r, -⟩ | ⟨-, h, r, -⟩ <;> rw [r] <;> assumption
  have wX : ∀ i, w i ∉ X := fun i => by rcases xw i with ⟨-, h, -, r⟩ | ⟨h, -, -, r⟩ <;> rw [r] <;> assumption
  have pe : ∀ i, Pr (e i) (x i) (w i) := fun i => by
    rcases xw i with ⟨-, -, r1, r2⟩ | ⟨-, -, r1, r2⟩ <;> rw [r1, r2]
    · exact Or.inl rfl
    · exact Or.inr rfl
  have eA : ∀ i, e i ∈ A := fun i => (mem_cut.1 (emem i)).1
  have wo : ∀ i, w i ∈ outers A X := fun i => mem_outers.2 ⟨wX i, x i, xX i, pr_nb (pr_symm (pe i)) (eA i)⟩
  have winj : ∀ i j, w i = w j → i = j := by
    intro i j k
    have xe : x i = x j := by
      apply Finset.card_le_one.1 (one (w i) (wX i))
      · exact Finset.mem_inter.2 ⟨mem_nbs.2 (pr_nb (pr_symm (pe i)) (eA i)), xX i⟩
      · exact Finset.mem_inter.2 ⟨mem_nbs.2 (by rw [k]; exact pr_nb (pr_symm (pe j)) (eA j)), xX j⟩
    exact einj i j (pr_unique o (eA i) (eA j) (pe i) (by rw [xe, k]; exact pe j))
  -- a map of the inside of X and the star
  have insNe : inside A X ≠ A := fun k => by
    have m := eA 0
    rw [← k, mem_inside] at m
    exact (mem_cut.1 (emem 0)).2 (iff_of_true m.2.1 m.2.2)
  obtain ⟨g, hg⟩ := L.proper (inside A X) inside_subset insNe
  obtain ⟨star, hstar⟩ := paley_spokes (fun i => g (x i)) (fun i => decide ((e i).2 ∈ X))
  let s : ℕ → Bool := fun v => if v = w 0 then !star 0 else if v = w 1 then !star 1 else !star 2
  have sw : ∀ i, s (w i) = !star i := by
    have a : w 1 ≠ w 0 := fun k => by have := winj 1 0 k; simp at this
    have b : w 2 ≠ w 0 := fun k => by have := winj 2 0 k; simp at this
    have b' : w 2 ≠ w 1 := fun k => by have := winj 2 1 k; simp at this
    intro i
    fin_cases i
    · simp [s]
    · simp [s, a]
    · simp [s, b, b']
  refine ⟨s, ?_⟩
  let B := collapse A X z s
  have suppB : supp B = insert z (supp A \ X) := supp_collapse hn
  have outC : (outers A X).card = 3 := by
    apply le_antisymm
    · exact (Finset.card_image_le).trans c3.le
    · have sub : ({w 0, w 1, w 2} : Finset ℕ) ⊆ outers A X := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> exact wo _
      have : ({w 0, w 1, w 2} : Finset ℕ).card = 3 :=
        Finset.card_eq_three.2 ⟨w 0, w 1, w 2, fun k => by have := winj 0 1 k; simp at this,
          fun k => by have := winj 0 2 k; simp at this, fun k => by have := winj 1 2 k; simp at this, rfl⟩
      rw [← this]
      exact Finset.card_le_card sub
  have cubic : ∀ v ∈ supp B, deg B v = 3 := by
    intro v hv
    rw [suppB, Finset.mem_insert, Finset.mem_sdiff] at hv
    by_cases vz : v = z
    · subst vz
      rw [deg_collapse_new o hz, outC]
    · rcases hv with r | ⟨vA, vX⟩
      · exact absurd r vz
      · rw [deg_collapse_eq o hz one vX vz]
        exact L.cubic h0 v vA
  have oB : Oriented B := oriented_collapse o hz
  have three : ∀ Y ⊆ supp B, Y.Nonempty → Y ≠ supp B → 3 ≤ (cut B Y).card := by
    intro Y hYB hYn hYne
    rw [card_cut_collapse o hz one Y]
    have old : ∀ v ∈ Y, v ≠ z → v ∈ supp A ∧ v ∉ X := by
      intro v hv vz
      have := hYB hv
      rw [suppB, Finset.mem_insert, Finset.mem_sdiff] at this
      rcases this with r | r
      · exact absurd r vz
      · exact r
    apply L.three h0
    · intro v hv
      unfold lift at hv
      split_ifs at hv with zY
      · rcases Finset.mem_union.1 hv with r | r
        · obtain ⟨vz, vY⟩ := Finset.mem_erase.1 r
          exact (old v vY vz).1
        · exact hX r
      · obtain ⟨vY, -⟩ := Finset.mem_sdiff.1 hv
        exact (old v vY (fun k => zY (k ▸ vY))).1
    · unfold lift
      split_ifs with zY
      · obtain ⟨v, hv⟩ := hne
        exact ⟨v, Finset.mem_union_right _ hv⟩
      · obtain ⟨v, hv⟩ := hYn
        exact ⟨v, Finset.mem_sdiff.2 ⟨hv, (old v hv (fun k => zY (k ▸ hv))).2⟩⟩
    · intro k
      unfold lift at k
      split_ifs at k with zY
      · obtain ⟨v, hv, vY⟩ : ∃ v ∈ supp B, v ∉ Y := by
          by_contra k'
          push Not at k'
          exact hYne (Finset.Subset.antisymm hYB k')
        have vz : v ≠ z := fun r => vY (r ▸ zY)
        rw [suppB, Finset.mem_insert, Finset.mem_sdiff] at hv
        rcases hv with r | ⟨vA, vX⟩
        · exact vz r
        · rw [← k] at vA
          rcases Finset.mem_union.1 vA with r | r
          · exact vY (Finset.mem_erase.1 r).2
          · exact vX r
      · obtain ⟨v, hv⟩ := hne
        have := hX hv
        rw [← k] at this
        exact (Finset.mem_sdiff.1 this).2 hv
  have cB : Cub B := ⟨oB, cubic, three⟩
  have card : (supp B).card < (supp A).card := by
    have := card_supp_collapse (s := s) hn hz hX
    show (supp (collapse A X z s)).card < (supp A).card
    omega
  refine ⟨cB, card, ?_⟩
  -- the contraction has no map
  have nomap : ¬ Maps B := by
    rintro ⟨f, hf⟩
    have inc : ∀ i, incident (star i) (f (w i)) (f z) := by
      intro i
      have key := hf _ (newArc_mem (z := z) (s := s) (wo i))
      rw [newArc, sw i] at key
      revert key
      cases star i <;> intro key <;> simpa [incident] using key
    obtain ⟨φ, hφ, hinc⟩ := hstar (fun i => f (w i)) (f z) inc
    apply L.nomap
    refine ⟨fun v => if v ∈ X then φ (g v) else f v, fun a ha => ?_⟩
    by_cases h1 : a.1 ∈ X <;> by_cases h2 : a.2 ∈ X
    · simp only [h1, h2, ↓reduceIte]
      exact hφ _ _ (hg a (mem_inside.2 ⟨ha, h1, h2⟩))
    · obtain ⟨i, rfl⟩ := ecut a (mem_cut.2 ⟨ha, by tauto⟩)
      have hi : incident (decide ((e i).2 ∈ X)) (f (w i)) (φ (g (x i))) := hinc i
      rcases xw i with ⟨-, -, r1, r2⟩ | ⟨k1, -, -, -⟩
      · rw [r1, r2] at hi
        simp only [h1, h2, ↓reduceIte]
        simpa [incident, h2] using hi
      · exact absurd h1 k1
    · obtain ⟨i, rfl⟩ := ecut a (mem_cut.2 ⟨ha, by tauto⟩)
      have hi : incident (decide ((e i).2 ∈ X)) (f (w i)) (φ (g (x i))) := hinc i
      rcases xw i with ⟨k1, -, -, -⟩ | ⟨-, -, r1, r2⟩
      · exact absurd k1 h1
      · rw [r1, r2] at hi
        simp only [h1, h2, ↓reduceIte]
        simpa [incident, h2] using hi
    · simp only [h1, h2, ↓reduceIte]
      exact hf a (Finset.mem_union_left _ (mem_del.2 ⟨ha, h1, h2⟩))
  by_contra k
  push Not at k
  apply nomap
  refine L.ih B oB (fun v => ?_) card k
  by_cases hv : v ∈ supp B
  · rw [cubic v hv]
  · rw [deg_eq_zero.2 hv]; omega

end Seven.Obst
