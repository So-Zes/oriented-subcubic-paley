module

public import Draft.Parts.Obst.SumData

@[expose] public section

/-!
# Sides of three-arc cuts in a cubic least graph

* `Least.csides`: contracting one side X of a nontrivial cut with three arcs gives a copy of K4, the prism, the
  graph of order eight with two triangles, or the cube (a necklace would give a leaf); the other side is then
  described by `CSide`.
* `Least.tri_side`, `Least.cube_side`: the side X itself, when it is a triangle, or when the contraction of the
  other side is a cube (normalized by an automorphism of the cube).
* `Least.sum_false`: both sides together give a copy of a table graph, so A has a map or contains a member of
  the list.
-/
namespace Seven.Obst
open Seven Seven.Tables

theorem mo_of_univ {n : ℕ} {E : List (ℕ × ℕ)} (h : Universal n E) : MapsOrObs n E :=
  fun A g o i c => Or.inl (h A g o i c)

theorem Least.no_copy {A : Finset (ℕ × ℕ)} (L : Least A) {N : ℕ} {E : List (ℕ × ℕ)} {G : ℕ → ℕ}
    (T : MapsOrObs N E) (c : CopyOf A N E G) : False := by
  rcases T A G L.ori c.1 c.2 with h | ⟨S, hS, o⟩
  · exact L.nomap h
  · exact L.free S hS o

/-- three neighbours in a fixed order, and no loops -/
def GoodU (U : List (Fin 8 × Fin 8)) : Prop := Nb3 U ∧ ∀ e ∈ U, e.1 ≠ e.2

theorem good_K4 : GoodU UK4 := ⟨nb3_K4, by decide⟩
theorem good_pr : GoodU Upr := ⟨nb3_pr, by decide⟩
theorem good_ch : GoodU Uch := ⟨nb3_ch, by decide⟩
theorem good_cu : GoodU Ucu := ⟨nb3_cu, by decide⟩

theorem GoodU.qq_vs {U : List (Fin 8 × Fin 8)} (G : GoodU U) {j : Fin 8} (hj : j ∈ vsL U) {k : ℕ} (hk : k < 3) :
    qq U j k ∈ vsL U ∧ qq U j k ≠ j := by
  have m := mem_nbL.1 (qq_mem (G.1.1 j hj) hk)
  refine ⟨?_, fun e => ?_⟩
  · rcases m with m | m
    · exact mem_vsL.2 ⟨j, Or.inr m⟩
    · exact mem_vsL.2 ⟨j, Or.inl m⟩
  · rw [e] at m
    rcases m with m | m <;> exact G.2 _ m rfl

/-- a triangle avoiding a given vertex -/
def triB (U : List (Fin 8 × Fin 8)) (j : Fin 8) : Bool :=
  (List.finRange 8).any fun a => (List.finRange 8).any fun b => (List.finRange 8).any fun c =>
    U.contains (a, b) && U.contains (b, c) && U.contains (a, c) && a != j && b != j && c != j

def TriAvoid (U : List (Fin 8 × Fin 8)) : Prop := ∀ j : Fin 8, triB U j = true

theorem tri_K4 : TriAvoid UK4 := by unfold TriAvoid; decide
theorem tri_pr : TriAvoid Upr := by unfold TriAvoid; decide
theorem tri_ch : TriAvoid Uch := by unfold TriAvoid; decide

/-! ## The other side of a contraction -/

/-- the side `supp A \ X`, from a contraction of X which is a copy of U -/
structure CSide (A : Finset (ℕ × ℕ)) (X : Finset ℕ) (U : List (Fin 8 × Fin 8)) (j : Fin 8) (g : Fin 8 → ℕ) :
    Prop where
  side : Side A (supp A \ X) U j g
  hout : ∀ w ∈ outers A X, ∃ k < 3, w = g (qq U j k)
  outs : ∀ k < 3, g (qq U j k) ∈ outers A X
  arc : ∀ u v, (u, v) ∈ U → u ≠ j → v ≠ j → Nb A (g u) (g v)
  jv : j ∈ vsL U

section
variable {A : Finset (ℕ × ℕ)} {X : Finset ℕ}

theorem CSide.tri {U : List (Fin 8 × Fin 8)} {j : Fin 8} {g : Fin 8 → ℕ} (C : CSide A X U j g)
    (hU : TriAvoid U) : ∃ a b c, Nb A a b ∧ Nb A b c ∧ Nb A a c := by
  have h := hU j
  simp only [triB, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, List.contains_iff_mem,
    bne_iff_ne, ne_eq] at h
  obtain ⟨a, b, c, ⟨⟨⟨⟨⟨ab, bc⟩, ac⟩, aj⟩, bj⟩, cj⟩⟩ := h
  exact ⟨g a, g b, g c, C.arc a b ab aj bj, C.arc b c bc bj cj, C.arc a c ac aj cj⟩

theorem cside_of {z : ℕ} {s : ℕ → Bool} (hz : z ∉ supp A) (hn : (cut A X).Nonempty)
    {U : List (Fin 8 × Fin 8)} (G : GoodU U) {g : Fin 8 → ℕ}
    (hm : ∀ x ∈ collapse A X z s, ∃ u v, (u, v) ∈ U ∧ (x = (g u, g v) ∨ x = (g v, g u)))
    (hr : ∀ u v, (u, v) ∈ U → (g u, g v) ∈ collapse A X z s ∨ (g v, g u) ∈ collapse A X z s)
    (hi : ∀ a b, a ∈ vsL U → b ∈ vsL U → g a = g b → a = b) : ∃ j, CSide A X U j g := by
  have zB : z ∈ supp (collapse A X z s) := by
    rw [supp_collapse (A := A) (X := X) (z := z) (s := s) hn]
    exact Finset.mem_insert_self _ _
  obtain ⟨w, hw⟩ := mem_supp.1 zB
  obtain ⟨e, he, q⟩ := nb_pr hw
  obtain ⟨u, v, huv, r⟩ := hm e he
  have uv : u ∈ vsL U ∧ v ∈ vsL U := ⟨mem_vsL.2 ⟨v, Or.inl huv⟩, mem_vsL.2 ⟨u, Or.inr huv⟩⟩
  have ex : ∃ j, j ∈ vsL U ∧ g j = z := by
    have q' : Pr e (g u) (g v) := r
    rcases pr_pair q q' with ⟨a1, -⟩ | ⟨a1, -⟩
    · exact ⟨u, uv.1, a1.symm⟩
    · exact ⟨v, uv.2, a1.symm⟩
  obtain ⟨j, hj, gj⟩ := ex
  obtain ⟨S, ho, os⟩ := side_of_copy hz hn (G.1.1 j hj) hm hr hi hj gj
  refine ⟨j, S, ho, os, fun u v huv uj vj => ?_, hj⟩
  have uv : u ∈ vsL U ∧ v ∈ vsL U := ⟨mem_vsL.2 ⟨v, Or.inl huv⟩, mem_vsL.2 ⟨u, Or.inr huv⟩⟩
  have gu : g u ≠ z := fun e => uj (hi u j uv.1 hj (e.trans gj.symm))
  have gv : g v ≠ z := fun e => vj (hi v j uv.2 hj (e.trans gj.symm))
  rcases hr u v huv with h | h
  · exact Nb.of_mem (collapse_old h (Or.inl rfl) gu gv)
  · exact Nb.of_mem' (collapse_old h (Or.inl rfl) gv gu)

theorem Least.csides (L : Least A) (h0 : twos A = ∅) (hX : X ⊆ supp A) (h2 : 2 ≤ X.card)
    (hY : X.card + 2 ≤ (supp A).card) (hc : (cut A X).card ≤ 3) :
    ∃ j g, CSide A X UK4 j g ∨ CSide A X Upr j g ∨ CSide A X Uch j g ∨ CSide A X Ucu j g := by
  obtain ⟨z, hz⟩ := exists_fresh (supp A)
  obtain ⟨s, c, -, S, hS, oS⟩ := L.contract h0 hX h2 hY hc hz
  have hn : (cut A X).Nonempty := by
    have hne : X.Nonempty := Finset.card_pos.1 (by omega)
    have hne' : X ≠ supp A := fun e => by rw [e] at hY; omega
    have := L.three h0 X hX hne hne'
    exact Finset.card_pos.1 (by omega)
  have one := L.one h0 hX hY hc
  rcases cub_cls' c hS oS with ⟨a, b, d, e, nd, hB⟩ | hneck | ⟨l, hl, g, hg, hB⟩
  · let g : Fin 8 → ℕ := fun v => [a, b, d, e].getD v.val 0
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true] at nd
    have hm : ∀ x ∈ collapse A X z s, ∃ u v, (u, v) ∈ UK4 ∧ (x = (g u, g v) ∨ x = (g v, g u)) := by
      intro x hx
      rw [hB] at hx
      simp only [TT, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, 1, by decide, Or.inl rfl⟩
      · exact ⟨0, 2, by decide, Or.inl rfl⟩
      · exact ⟨0, 3, by decide, Or.inl rfl⟩
      · exact ⟨1, 2, by decide, Or.inl rfl⟩
      · exact ⟨1, 3, by decide, Or.inl rfl⟩
      · exact ⟨2, 3, by decide, Or.inl rfl⟩
    have hr : ∀ u v, (u, v) ∈ UK4 → (g u, g v) ∈ collapse A X z s ∨ (g v, g u) ∈ collapse A X z s := by
      intro u v huv
      left
      rw [hB]
      simp only [UK4, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [TT, g]
    have hi : ∀ u v, u ∈ vsL UK4 → v ∈ vsL UK4 → g u = g v → u = v := by
      intro u v hu hv huv
      have hu' := uk4_vs u hu
      have hv' := uk4_vs v hv
      obtain ⟨u, pu⟩ := u
      obtain ⟨v, pv⟩ := v
      simp only at hu' hv'
      interval_cases u <;> interval_cases v <;> first | rfl | (simp [g] at huv; omega)
    obtain ⟨j, C⟩ := cside_of hz hn good_K4 hm hr hi
    exact ⟨j, g, Or.inl C⟩
  · obtain ⟨h, k, p, y, Lf, zh, zk, zp⟩ := neck_avoid c hneck z
    obtain ⟨y', Lf'⟩ := leaf_lift hz one hn Lf zh zk zp
    exact (L.no_leaf h0 Lf').elim
  · rcases mem_sporadic hl with rfl | rfl | rfl | rfl
    · obtain ⟨hm, hr, hi⟩ := copy_facts hB hg und_spor0.1 und_spor0.2
      obtain ⟨j, C⟩ := cside_of hz hn good_pr hm hr hi
      exact ⟨j, g, Or.inr (Or.inl C)⟩
    · obtain ⟨hm, hr, hi⟩ := copy_facts hB hg und_spor1.1 und_spor1.2
      obtain ⟨j, C⟩ := cside_of hz hn good_pr hm hr hi
      exact ⟨j, g, Or.inr (Or.inl C)⟩
    · obtain ⟨hm, hr, hi⟩ := copy_facts hB hg und_spor2.1 und_spor2.2
      obtain ⟨j, C⟩ := cside_of hz hn good_ch hm hr hi
      exact ⟨j, g, Or.inr (Or.inr (Or.inl C))⟩
    · obtain ⟨hm, hr, hi⟩ := copy_facts hB hg und_spor3.1 und_spor3.2
      obtain ⟨j, C⟩ := cside_of hz hn good_cu hm hr hi
      exact ⟨j, g, Or.inr (Or.inr (Or.inr C))⟩

/-! ## The side X -/

theorem Least.ports (L : Least A) (h0 : twos A = ∅) (hX : X ⊆ supp A) (h2 : 2 ≤ X.card)
    (hc : (cut A X).card ≤ 3) {w : ℕ → ℕ} (hw : ∀ k < 3, w k ∈ outers A X)
    (winj : ∀ k < 3, ∀ m < 3, w k = w m → k = m) :
    ∃ t : ℕ → ℕ, (∀ k < 3, t k ∈ X ∧ Nb A (w k) (t k)) ∧ ∀ k < 3, ∀ m < 3, t k = t m → k = m := by
  have ex : ∀ k, ∃ x, k < 3 → x ∈ X ∧ Nb A (w k) x := by
    intro k
    by_cases hk : k < 3
    · obtain ⟨-, x, hx, n⟩ := mem_outers.1 (hw k hk)
      exact ⟨x, fun _ => ⟨hx, n⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose t ht using ex
  refine ⟨t, fun k hk => ht k hk, fun k hk m hm e => ?_⟩
  have card : (supp A \ X).card + 2 ≤ (supp A).card := by
    rw [Finset.card_sdiff_of_subset hX]
    have := Finset.card_le_card hX
    omega
  have one := L.one h0 Finset.sdiff_subset card (by rw [Seven.cut_compl]; exact hc)
  have wY : ∀ k < 3, w k ∈ supp A \ X := fun k hk => by
    obtain ⟨nX, x, -, n⟩ := mem_outers.1 (hw k hk)
    exact Finset.mem_sdiff.2 ⟨n.left_mem, nX⟩
  have nY : t k ∉ supp A \ X := fun h => (Finset.mem_sdiff.1 h).2 (ht k hk).1
  apply winj k hk m hm
  apply Finset.card_le_one.1 (one _ nY)
  · exact Finset.mem_inter.2 ⟨mem_nbs.2 (ht k hk).2.symm, wY k hk⟩
  · exact Finset.mem_inter.2 ⟨mem_nbs.2 (by rw [e]; exact (ht m hm).2.symm), wY m hm⟩

theorem fin_ne3 {k : ℕ} (hk : k < 3) (p : k < 8) : (⟨k, p⟩ : Fin 8) ≠ 3 := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem side_tri (o : Oriented A) (h3 : X.card = 3) {t : ℕ → ℕ}
    (ht : ∀ k < 3, t k ∈ X) (tinj : ∀ k < 3, ∀ m < 3, t k = t m → k = m) :
    Side A X UK4 3 (fun v => t v.val) ∧ ∀ k < 3, t (qq UK4 3 k).val = t k := by
  have cover : ∀ x ∈ X, ∃ k < 3, x = t k := by
    have sub : ({t 0, t 1, t 2} : Finset ℕ) ⊆ X := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      exacts [ht 0 (by omega), ht 1 (by omega), ht 2 (by omega)]
    have c3 : ({t 0, t 1, t 2} : Finset ℕ).card = 3 := by
      rw [Finset.card_eq_three]
      exact ⟨t 0, t 1, t 2, fun e => absurd (tinj 0 (by omega) 1 (by omega) e) (by omega),
        fun e => absurd (tinj 0 (by omega) 2 (by omega) e) (by omega),
        fun e => absurd (tinj 1 (by omega) 2 (by omega) e) (by omega), rfl⟩
    have eq := Finset.eq_of_subset_of_card_le sub (by omega)
    intro x hx
    rw [← eq] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    exacts [⟨0, by omega, rfl⟩, ⟨1, by omega, rfl⟩, ⟨2, by omega, rfl⟩]
  refine ⟨⟨fun a b ha hb a3 b3 e => ?_, fun a ha a3 => ?_, fun e he h1 h2 => ?_⟩,
    fun k hk => by rw [uk4_qq k hk]⟩
  · have := uk4_vs a ha
    have := uk4_vs b hb
    have a3' : a.val ≠ 3 := fun h => a3 (Fin.ext h)
    have b3' : b.val ≠ 3 := fun h => b3 (Fin.ext h)
    exact Fin.ext (tinj a.val (by omega) b.val (by omega) e)
  · have := uk4_vs a ha
    have a3' : a.val ≠ 3 := fun h => a3 (Fin.ext h)
    exact ht a.val (by omega)
  · obtain ⟨k, hk, ek⟩ := cover _ h1
    obtain ⟨m, hm, em⟩ := cover _ h2
    have km : k ≠ m := by
      rintro rfl
      exact o.ne (show (e.1, e.2) ∈ A from he) (ek.trans em.symm)
    rcases uk4_pairs ⟨k, by omega⟩ ⟨m, by omega⟩ hk hm (fun h => km (Fin.mk.inj h)) with h | h
    · exact ⟨⟨k, by omega⟩, ⟨m, by omega⟩, h, fin_ne3 hk _, fin_ne3 hm _, Or.inl (Prod.ext ek em)⟩
    · exact ⟨⟨m, by omega⟩, ⟨k, by omega⟩, h, fin_ne3 hm _, fin_ne3 hk _, Or.inr (Prod.ext ek em)⟩

theorem side_norm {j : Fin 8} {g : Fin 8 → ℕ} (S : Side A X Ucu j g)
    {φ : List (Fin 8)} (hφ : φ ∈ cubeAuts) (h7 : ap φ 7 = j) : Side A X Ucu 7 (fun v => g (ap φ v)) := by
  have nj : ∀ a, a ≠ 7 → ap φ a ≠ j := fun a a7 e => a7 (cube_inj φ hφ a 7 (e.trans h7.symm))
  refine ⟨fun a b _ _ a7 b7 e => cube_inj φ hφ a b
      (S.inj _ _ (cube_all _) (cube_all _) (nj a a7) (nj b b7) e),
    fun a _ a7 => S.mem _ (cube_all _) (nj a a7), fun e he h1 h2 => ?_⟩
  obtain ⟨u, v, huv, uj, vj, r⟩ := S.ins e he h1 h2
  obtain ⟨u', v', hc⟩ := cube_edge φ hφ u v huv
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
  obtain ⟨⟨hu, hv⟩, hm | hm⟩ := hc
  · refine ⟨u', v', hm, ?_, ?_, ?_⟩
    · rintro rfl
      exact uj (hu.symm.trans h7)
    · rintro rfl
      exact vj (hv.symm.trans h7)
    · simp only [hu, hv]
      exact r
  · refine ⟨v', u', hm, ?_, ?_, ?_⟩
    · rintro rfl
      exact vj (hv.symm.trans h7)
    · rintro rfl
      exact uj (hu.symm.trans h7)
    · simp only [hu, hv]
      exact r.symm

theorem Least.tri_side (L : Least A) (h0 : twos A = ∅) (hX : X ⊆ supp A) (h3 : X.card = 3)
    (hc : (cut A X).card ≤ 3) {U : List (Fin 8 × Fin 8)} {j : Fin 8} {g : Fin 8 → ℕ} (G : GoodU U)
    (C : CSide A X U j g) :
    ∃ g' : Fin 8 → ℕ, Side A X UK4 3 g' ∧ ∀ k < 3, g' (qq UK4 3 k) ∈ X ∧ Nb A (g (qq U j k)) (g' (qq UK4 3 k)) := by
  have winj : ∀ k < 3, ∀ m < 3, g (qq U j k) = g (qq U j m) → k = m := by
    intro k hk m hm e
    have qk := G.qq_vs C.jv hk
    have qm := G.qq_vs C.jv hm
    exact G.1.2 j C.jv k hk m hm (C.side.inj _ _ qk.1 qm.1 qk.2 qm.2 e)
  obtain ⟨t, ht, tinj⟩ := L.ports h0 hX (by omega) hc C.outs winj
  obtain ⟨S, hq⟩ := side_tri L.ori h3 (fun k hk => (ht k hk).1) tinj
  refine ⟨fun v => t v.val, S, fun k hk => ?_⟩
  simp only [hq k hk]
  exact ht k hk

theorem Least.cube_side (L : Least A) (h0 : twos A = ∅) (hX : X ⊆ supp A) (h2 : 2 ≤ X.card)
    (hc : (cut A X).card ≤ 3) {j j1 : Fin 8} {g g1 : Fin 8 → ℕ} (C : CSide A X Ucu j g)
    (C1 : CSide A (supp A \ X) Ucu j1 g1) :
    ∃ g' : Fin 8 → ℕ, Side A X Ucu 7 g' ∧ ∀ k < 3, g' (qq Ucu 7 k) ∈ X ∧ Nb A (g (qq Ucu j k)) (g' (qq Ucu 7 k)) := by
  have winj : ∀ k < 3, ∀ m < 3, g (qq Ucu j k) = g (qq Ucu j m) → k = m := by
    intro k hk m hm e
    have qk := GoodU.qq_vs good_cu C.jv hk
    have qm := GoodU.qq_vs good_cu C.jv hm
    exact good_cu.1.2 j C.jv k hk m hm (C.side.inj _ _ qk.1 qm.1 qk.2 qm.2 e)
  obtain ⟨t, ht, tinj⟩ := L.ports h0 hX h2 hc C.outs winj
  have ex : ∀ k, ∃ m, k < 3 → m < 3 ∧ t k = g1 (qq Ucu j1 m) := by
    intro k
    by_cases hk : k < 3
    · have tout : t k ∈ outers A (supp A \ X) := by
        refine mem_outers.2 ⟨fun h => (Finset.mem_sdiff.1 h).2 (ht k hk).1, g (qq Ucu j k), ?_,
          (ht k hk).2.symm⟩
        obtain ⟨nX, x, -, n⟩ := mem_outers.1 (C.outs k hk)
        exact Finset.mem_sdiff.2 ⟨n.left_mem, nX⟩
      obtain ⟨m, hm, e⟩ := C1.hout _ tout
      exact ⟨m, fun _ => ⟨hm, e⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose m hm using ex
  have mne : ∀ k < 3, ∀ k' < 3, m k = m k' → k = k' := by
    intro k hk k' hk' e
    apply tinj k hk k' hk'
    rw [(hm k hk).2, (hm k' hk').2, e]
  have F := cube_flag j1 ⟨m 0, (hm 0 (by omega)).1⟩ ⟨m 1, (hm 1 (by omega)).1⟩ ⟨m 2, (hm 2 (by omega)).1⟩
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true, Fin.mk.injEq] at F
  rcases F with ((e | e) | e) | ⟨φ, hφ, ⟨⟨⟨h7, q0⟩, q1⟩, q2⟩⟩
  · exact absurd (mne 0 (by omega) 1 (by omega) e) (by omega)
  · exact absurd (mne 0 (by omega) 2 (by omega) e) (by omega)
  · exact absurd (mne 1 (by omega) 2 (by omega) e) (by omega)
  have S := side_norm C1.side hφ h7
  rw [Finset.sdiff_sdiff_eq_self hX] at S
  refine ⟨fun v => g1 (ap φ v), S, fun k hk => ?_⟩
  have q : ap φ (qq Ucu 7 k) = qq Ucu j1 (m k) := by
    interval_cases k
    exacts [q0, q1, q2]
  simp only [q, ← (hm k hk).2]
  exact ht k hk

/-! ## Both sides -/

theorem Least.sum_false (L : Least A) (h0 : twos A = ∅) (hX : X ⊆ supp A)
    (hY : X.card + 2 ≤ (supp A).card) (hc : (cut A X).card ≤ 3)
    {U U' : List (Fin 8 × Fin 8)} {j j' : Fin 8} {g g' : Fin 8 → ℕ} (C : CSide A X U j g)
    (SX : Side A X U' j' g') (ht : ∀ k < 3, g' (qq U' j' k) ∈ X ∧ Nb A (g (qq U j k)) (g' (qq U' j' k)))
    {N : ℕ} {E : List (ℕ × ℕ)} {ρ : List (Fin 8 × Bool)} (ok : SumOK U j U' j' N E ρ) (T : MapsOrObs N E) :
    False :=
  L.no_copy T (sum_copy (Y := supp A \ X)
    (fun v hv => if h : v ∈ X then Or.inl h else Or.inr (Finset.mem_sdiff.2 ⟨hv, h⟩))
    (fun _ hv h => (Finset.mem_sdiff.1 h).2 hv) C.side SX (hc_of (L.one h0 hX hY hc) C.hout ht) ok)

end

end Seven.Obst
