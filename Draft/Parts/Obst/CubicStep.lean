module

public import Draft.Parts.Obst.SumSide
public import Draft.Parts.Obst.Reduce
public import Draft.Parts.Obst.MixedNeck
public import Draft.Parts.Obst.ChainCubic
public import Draft.Parts.Tables.Base

@[expose] public section

/-!
# The cubic step

A cubic least graph A of order n (even, at least four) does not exist:

* n = 4: A is an orientation of K4 (`K4Table`).
* A has a triangle T and n ≥ 6: the cut of T has three arcs; contract T.  The contraction is a copy of K4, of
  the prism, of the graph of order eight with two triangles, or of the cube (a necklace gives a leaf), and A is
  a copy of the prism, of the graph with two triangles, of four K4, or of K4 summed with the cube.
* no triangle, and a nontrivial cut X with three arcs: both contractions are cubes (the other graphs have a
  triangle away from the new vertex), and A is a copy of the sum of two cubes.
* no triangle and no such cut: A is cyclically four-edge-connected, so n = 6, and A has two vertices with three
  common neighbours, a leaf.
-/
namespace Seven.Obst
open Seven Seven.Tables

variable {A : Finset (ℕ × ℕ)}

theorem k4_edge : ∀ i < 4, ∀ i' < 4, i ≠ i' → (i, i') ∈ edgesK4 ∨ (i', i) ∈ edgesK4 := by
  intro i hi i' hi' ne
  interval_cases i <;> interval_cases i' <;> first | exact absurd rfl ne | decide

theorem Least.nbs_three (L : Least A) (h0 : twos A = ∅) {v : ℕ} (hv : v ∈ supp A) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ nbs A v = {a, b, c} := by
  have c3 : (nbs A v).card = 3 := by rw [← deg_eq_card_nbs L.ori]; exact L.cubic h0 v hv
  exact Finset.card_eq_three.1 c3

theorem Least.k4_case (L : Least A) (h0 : twos A = ∅) (k4 : K4Table) {v : ℕ} (hv : v ∈ supp A)
    (n4 : (supp A).card = 4) : False := by
  have o := L.ori
  obtain ⟨a, b, c, ab, ac, bc, hn⟩ := L.nbs_three h0 hv
  have va : Nb A v a := mem_nbs.1 (by rw [hn]; simp)
  have vb : Nb A v b := mem_nbs.1 (by rw [hn]; simp)
  have vc : Nb A v c := mem_nbs.1 (by rw [hn]; simp)
  have nva := o.ne_of_nb va
  have nvb := o.ne_of_nb vb
  have nvc := o.ne_of_nb vc
  have sub : ({v, a, b, c} : Finset ℕ) ⊆ supp A := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [hv, va.right_mem, vb.right_mem, vc.right_mem]
  have c4 : ({v, a, b, c} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_eq_three.2 ⟨a, b, c, ab, ac, bc, rfl⟩]
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  let g : ℕ → ℕ := fun i => [v, a, b, c].getD i 0
  have cover : ∀ x ∈ supp A, ∃ i < 4, x = g i := by
    intro x hx
    rw [← eq] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [⟨0, by omega, rfl⟩, ⟨1, by omega, rfl⟩, ⟨2, by omega, rfl⟩, ⟨3, by omega, rfl⟩]
  have ginj : ∀ i j, i < 4 → j < 4 → g i = g j → i = j := by
    intro i j hi hj e
    interval_cases i <;> interval_cases j <;> first | rfl | (simp [g] at e; omega)
  refine L.no_copy k4 ⟨ginj, fun x hx => ?_⟩
  obtain ⟨i, hi, ei⟩ := cover _ (fst_mem_supp hx)
  obtain ⟨i', hi', ei'⟩ := cover _ (snd_mem_supp hx)
  have ne : i ≠ i' := by
    rintro rfl
    exact o.ne (show (x.1, x.2) ∈ A from hx) (ei.trans ei'.symm)
  rcases k4_edge i hi i' hi' ne with h | h
  · exact ⟨(i, i'), h, Or.inl (Prod.ext ei ei')⟩
  · exact ⟨(i', i), h, Or.inr (Prod.ext ei ei')⟩

theorem Least.k33_case (L : Least A) (h0 : twos A = ∅) (nt : ¬ ∃ a b c, Nb A a b ∧ Nb A b c ∧ Nb A a c)
    {v : ℕ} (hv : v ∈ supp A) (n6 : (supp A).card = 6) : False := by
  have o := L.ori
  obtain ⟨a, b, c, ab, ac, bc, hn⟩ := L.nbs_three h0 hv
  have va : Nb A v a := mem_nbs.1 (by rw [hn]; simp)
  have vb : Nb A v b := mem_nbs.1 (by rw [hn]; simp)
  have vc : Nb A v c := mem_nbs.1 (by rw [hn]; simp)
  have nva := o.ne_of_nb va
  have nvb := o.ne_of_nb vb
  have nvc := o.ne_of_nb vc
  have sub : ({v, a, b, c} : Finset ℕ) ⊆ supp A := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [hv, va.right_mem, vb.right_mem, vc.right_mem]
  have c4 : ({v, a, b, c} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_eq_three.2 ⟨a, b, c, ab, ac, bc, rfl⟩]
  obtain ⟨D, hD⟩ : ∃ D, D = supp A \ {v, a, b, c} := ⟨_, rfl⟩
  have cD : D.card = 2 := by rw [hD, Finset.card_sdiff_of_subset sub]; omega
  have outD : ∀ d ∈ D, d ∈ supp A ∧ d ≠ v ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c := by
    intro d hd
    rw [hD, Finset.mem_sdiff] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    exact hd
  have vD : v ∉ D := fun h => (outD v h).2.1 rfl
  have full : ∀ x, Nb A v x → ∀ d ∈ D, Nb A x d := by
    intro x vx d hd
    have c3x : (nbs A x).card = 3 := by rw [← deg_eq_card_nbs o]; exact L.cubic h0 x vx.right_mem
    have sub' : nbs A x ⊆ insert v D := by
      intro y hy
      have xy := mem_nbs.1 hy
      by_cases yv : y = v
      · rw [yv]
        exact Finset.mem_insert_self _ _
      apply Finset.mem_insert_of_mem
      rw [hD]
      refine Finset.mem_sdiff.2 ⟨xy.right_mem, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h | h)
      · exact yv h
      · exact nt ⟨v, x, y, vx, xy, h ▸ va⟩
      · exact nt ⟨v, x, y, vx, xy, h ▸ vb⟩
      · exact nt ⟨v, x, y, vx, xy, h ▸ vc⟩
    have eq := Finset.eq_of_subset_of_card_le sub' (by rw [Finset.card_insert_of_notMem vD, cD, c3x])
    have : d ∈ nbs A x := by rw [eq]; exact Finset.mem_insert_of_mem hd
    exact mem_nbs.1 this
  obtain ⟨d, e, de, hde⟩ := Finset.card_eq_two.1 cD
  have hd : d ∈ D := by rw [hde]; simp
  have he : e ∈ D := by rw [hde]; simp
  have od := outD d hd
  have oe := outD e he
  have cA : Cub A := ⟨o, L.cubic h0, L.three h0⟩
  have adj : ∀ i < 3, Nb A v (f3 a b c i) ∧ Nb A d (f3 a b c i) := by
    intro i hi
    interval_cases i
    · exact ⟨va, (full a va d hd).symm⟩
    · exact ⟨vb, (full b vb d hd).symm⟩
    · exact ⟨vc, (full c vc d hd).symm⟩
  have ph : ∀ i < 3, f3 a b c i ≠ v ∧ f3 a b c i ≠ d := by
    intro i hi
    interval_cases i <;> simp only [f3_zero, f3_one, f3_two] <;> omega
  have wp : ∀ i < 3, e ≠ f3 a b c i := by
    intro i hi
    interval_cases i <;> simp only [f3_zero, f3_one, f3_two] <;> omega
  obtain ⟨y, Lf⟩ := cA.k23_leaf (h := v) (k := d) (w := e) (fun h => od.2.1 h.symm) ph (f3_inj ab ac bc) adj
    oe.1 oe.2.1 (Ne.symm de) wp
  exact L.no_leaf h0 Lf

theorem Least.tri_case (L : Least A) (h0 : twos A = ∅) (pr : PrismTable) (ch3 : Chain3Table)
    (tsu : ThreeSumUniversal) (n6 : 6 ≤ (supp A).card) {a b c : ℕ} (ab : Nb A a b) (bc : Nb A b c)
    (ac : Nb A a c) : False := by
  have o := L.ori
  have nab := o.ne_of_nb ab
  have nbc := o.ne_of_nb bc
  have nac := o.ne_of_nb ac
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = {a, b, c} := ⟨_, rfl⟩
  have T3 : T.card = 3 := by rw [hT]; exact Finset.card_eq_three.2 ⟨a, b, c, nab, nac, nbc, rfl⟩
  have aT : a ∈ T := by rw [hT]; simp
  have bT : b ∈ T := by rw [hT]; simp
  have cT : c ∈ T := by rw [hT]; simp
  have hX : T ⊆ supp A := by
    intro x hx
    rw [hT] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    exacts [ab.left_mem, ab.right_mem, bc.right_mem]
  have hc : (cut A T).card ≤ 3 := by
    have cc := cubic_cut (A := A) (X := T) (fun v hv => L.cubic h0 v (hX hv))
    obtain ⟨e1, h1, q1⟩ := nb_pr ab
    obtain ⟨e2, h2, q2⟩ := nb_pr bc
    obtain ⟨e3, h3, q3⟩ := nb_pr ac
    have ins : ∀ e ∈ A, ∀ x y, Pr e x y → x ∈ T → y ∈ T → e ∈ inside A T := by
      intro e he x y q hx hy
      refine Finset.mem_filter.2 ⟨he, ?_⟩
      rcases q with rfl | rfl
      exacts [⟨hx, hy⟩, ⟨hy, hx⟩]
    have sub : ({e1, e2, e3} : Finset (ℕ × ℕ)) ⊆ inside A T := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact ins _ h1 a b q1 aT bT
      · exact ins _ h2 b c q2 bT cT
      · exact ins _ h3 a c q3 aT cT
    have d12 : e1 ≠ e2 := by
      rintro rfl
      rcases pr_pair q1 q2 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega
    have d13 : e1 ≠ e3 := by
      rintro rfl
      rcases pr_pair q1 q3 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega
    have d23 : e2 ≠ e3 := by
      rintro rfl
      rcases pr_pair q2 q3 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega
    have := Finset.card_le_card sub
    rw [Finset.card_eq_three.2 ⟨e1, e2, e3, d12, d13, d23, rfl⟩] at this
    omega
  obtain ⟨j, g, C | C | C | C⟩ := L.csides h0 hX (by omega) (by omega) hc
  · obtain ⟨g', S, ht⟩ := L.tri_side h0 hX T3 hc good_K4 C
    exact L.sum_false h0 hX (by omega) hc C S ht (sum_K4 j (vs_K4 j C.jv)) pr
  · obtain ⟨g', S, ht⟩ := L.tri_side h0 hX T3 hc good_pr C
    exact L.sum_false h0 hX (by omega) hc C S ht (sum_pr j (vs_pr j C.jv)) ch3
  · obtain ⟨g', S, ht⟩ := L.tri_side h0 hX T3 hc good_ch C
    exact L.sum_false h0 hX (by omega) hc C S ht (sum_ch j) (mo_of_univ (tsu.2.2.2.2 _ (fourE_mem j)))
  · obtain ⟨g', S, ht⟩ := L.tri_side h0 hX T3 hc good_cu C
    exact L.sum_false h0 hX (by omega) hc C S ht (sum_cu j) (mo_of_univ tsu.2.1)

theorem Least.cut_case (L : Least A) (h0 : twos A = ∅) (tsu : ThreeSumUniversal)
    (nt : ¬ ∃ a b c, Nb A a b ∧ Nb A b c ∧ Nb A a c) {X : Finset ℕ} (hX : X ⊆ supp A) (h2 : 2 ≤ X.card)
    (hY : X.card + 2 ≤ (supp A).card) (hc : (cut A X).card ≤ 3) : False := by
  have cube : ∀ Z : Finset ℕ, Z ⊆ supp A → 2 ≤ Z.card → Z.card + 2 ≤ (supp A).card → (cut A Z).card ≤ 3 →
      ∃ j g, CSide A Z Ucu j g := by
    intro Z hZ z2 zY zc
    obtain ⟨j, g, C | C | C | C⟩ := L.csides h0 hZ z2 zY zc
    · exact (nt (C.tri tri_K4)).elim
    · exact (nt (C.tri tri_pr)).elim
    · exact (nt (C.tri tri_ch)).elim
    · exact ⟨j, g, C⟩
  obtain ⟨j, g, C⟩ := cube X hX h2 hY hc
  have cY : (supp A \ X).card = (supp A).card - X.card := Finset.card_sdiff_of_subset hX
  have := Finset.card_le_card hX
  obtain ⟨j1, g1, C1⟩ := cube (supp A \ X) Finset.sdiff_subset (by omega) (by omega)
    (by rw [Seven.cut_compl]; exact hc)
  obtain ⟨g', S, ht⟩ := L.cube_side h0 hX h2 hc C C1
  exact L.sum_false h0 hX hY hc C S ht (sum_cc j) (mo_of_univ tsu.2.2.2.1)

theorem cubicStep_of (k4 : K4Table) (pr : PrismTable) (ch3 : Chain3Table) (tsu : ThreeSumUniversal) :
    CubicStep := by
  intro A L h0 h8
  have o := L.ori
  have cub := L.cubic h0
  obtain ⟨e0, he0⟩ : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact L.nomap ⟨fun _ => 0, fun e he => absurd he (Finset.notMem_empty e)⟩
  have v0 : e0.1 ∈ supp A := fst_mem_supp he0
  have n4 : 4 ≤ (supp A).card := by
    have c3 : (nbs A e0.1).card = 3 := by rw [← deg_eq_card_nbs o]; exact cub _ v0
    have sub : insert e0.1 (nbs A e0.1) ⊆ supp A :=
      Finset.insert_subset v0 (fun w h => (mem_nbs.1 h).right_mem)
    have := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem (fun h => o.not_nb_self (mem_nbs.1 h)), c3] at this
    omega
  obtain ⟨r, hr⟩ := cubic_even cub
  by_cases e4 : (supp A).card = 4
  · exact L.k4_case h0 k4 v0 e4
  have n6 : 6 ≤ (supp A).card := by omega
  by_cases tri : ∃ a b c, Nb A a b ∧ Nb A b c ∧ Nb A a c
  · obtain ⟨a, b, c, ab, bc, ac⟩ := tri
    exact L.tri_case h0 pr ch3 tsu n6 ab bc ac
  by_cases cut3 : ∃ X ⊆ supp A, 2 ≤ X.card ∧ X.card + 2 ≤ (supp A).card ∧ (cut A X).card ≤ 3
  · obtain ⟨X, hX, h2, hY, hc⟩ := cut3
    exact L.cut_case h0 tsu tri hX h2 hY hc
  have c4 : C4C A := ⟨o, cub, fun X hX hn => L.three h0 X (Finset.ssubset_iff_subset_ne.1 hX).1 hn
    (Finset.ssubset_iff_subset_ne.1 hX).2, fun X hX h2 hY => by
      by_contra k
      exact cut3 ⟨X, hX, h2, hY, by omega⟩⟩
  have := h8 c4
  exact L.k33_case h0 tri v0 (by omega)

/-- Theorem S from the three tables of `TablesNeeded` -/
theorem obstructionTheorem_of (k4 : K4Table) (pr : PrismTable) (ch3 : Chain3Table) : Stmt.ObstructionTheorem :=
  obstruction_theorem_of mixedStep (cubicStep_of k4 pr ch3 threeSumUniversal)

end Seven.Obst
