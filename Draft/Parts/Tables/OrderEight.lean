module

public import Draft.Parts.Contract
public import Draft.Parts.Arcs.Calc
public import Draft.Parts.Kernel.Bridge
public import Draft.Parts.Tables.U_Ladder8
public import Draft.Parts.Tables.CubeCopies

@[expose] public section

/-!
# Order eight

A cyclically four-edge-connected cubic graph of order eight has no triangle (a triangle would have a cut of
three arcs).  With a vertex, its three neighbours and the four other vertices it is in the normal form of the
table `Eight`, so it is a copy of the 8-cycle with its long diagonals (all orientations have maps, table
`U_Ladder8`) or of the cube (all orientations have maps except the 48 copies of the fourth sporadic member
or its reverse, table `U_Cube`).
-/
namespace Seven.Tables.OrderEight
open Seven Seven.Slice Seven.Tables.Eight Seven.Tables.CubeCopies

variable {A : Finset (ℕ × ℕ)}

/-! ## Triangles -/

theorem tri_cut (o : Oriented A) (cub : ∀ v ∈ supp A, deg A v = 3) {x y z : ℕ} (hxy : Nb A x y)
    (hyz : Nb A y z) (hxz : Nb A x z) : (cut A {x, y, z}).card ≤ 3 := by
  have key : ∀ v w w', Nb A v w → Nb A v w' → w ≠ w' → w ∈ ({x, y, z} : Finset ℕ) →
      w' ∈ ({x, y, z} : Finset ℕ) → (nbs A v \ {x, y, z}).card ≤ 1 := by
    intro v w w' h h' n hw hw'
    have h3 : (nbs A v).card = 3 := by rw [← deg_eq_card_nbs o]; exact cub v h.left_mem
    have h2 : 2 ≤ (nbs A v ∩ {x, y, z}).card := by
      have s : ({w, w'} : Finset ℕ) ⊆ nbs A v ∩ {x, y, z} := by
        intro u hu
        rw [Finset.mem_insert, Finset.mem_singleton] at hu
        rw [Finset.mem_inter, mem_nbs]
        rcases hu with rfl | rfl
        · exact ⟨h, hw⟩
        · exact ⟨h', hw'⟩
      have := Finset.card_le_card s
      rwa [Finset.card_pair n] at this
    have := Finset.card_sdiff_add_card_inter (nbs A v) {x, y, z}
    omega
  have nxy := o.ne_of_nb hxy
  have nyz := o.ne_of_nb hyz
  have nxz := o.ne_of_nb hxz
  rw [card_cut_eq_sum o]
  calc ∑ v ∈ ({x, y, z} : Finset ℕ), (nbs A v \ {x, y, z}).card ≤ ∑ _v ∈ ({x, y, z} : Finset ℕ), 1 := by
        apply Finset.sum_le_sum
        intro v hv
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact key _ _ _ hxy hxz nyz (by simp) (by simp)
        · exact key _ _ _ hxy.symm hyz nxz (by simp) (by simp)
        · exact key _ _ _ hxz.symm hyz.symm nxy (by simp) (by simp)
    _ ≤ 3 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_one]; exact Finset.card_le_three

/-! ## The normal form -/

theorem setup (c : C4C A) (h8 : (supp A).card = 8) : ∃ g : Fin 8 → ℕ, Function.Injective g ∧
    (∀ i, g i ∈ supp A) ∧ (∀ u ∈ supp A, ∃ i, g i = u) ∧ Nb A (g 0) (g 1) ∧ Nb A (g 0) (g 2) ∧
    Nb A (g 0) (g 3) ∧ ¬ Nb A (g 0) (g 4) ∧ ¬ Nb A (g 0) (g 5) ∧ ¬ Nb A (g 0) (g 6) ∧ ¬ Nb A (g 0) (g 7) := by
  obtain ⟨v, hv⟩ : (supp A).Nonempty := Finset.card_pos.1 (by omega)
  have hN : (nbs A v).card = 3 := by rw [← deg_eq_card_nbs c.oriented]; exact c.cubic v hv
  obtain ⟨a, b, d, hab, had, hbd, hN'⟩ := Finset.card_eq_three.1 hN
  have ma : Nb A v a := mem_nbs.1 (by rw [hN']; simp)
  have mb : Nb A v b := mem_nbs.1 (by rw [hN']; simp)
  have md : Nb A v d := mem_nbs.1 (by rw [hN']; simp)
  have hva := c.oriented.ne_of_nb ma
  have hvb := c.oriented.ne_of_nb mb
  have hvd := c.oriented.ne_of_nb md
  have hsub : ({v, a, b, d} : Finset ℕ) ⊆ supp A := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    exacts [hv, ma.right_mem, mb.right_mem, md.right_mem]
  have h4 : ({v, a, b, d} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hva, hvb, hvd]), Finset.card_eq_three.2 ⟨a, b, d, hab, had, hbd, rfl⟩]
  have hRc : (supp A \ {v, a, b, d}).card = 4 := by
    have := Finset.card_sdiff_add_card_eq_card hsub
    omega
  obtain ⟨r0, T, h0T, hT, hTc⟩ := Finset.card_eq_succ.1 hRc
  obtain ⟨r1, r2, r3, h12, h13, h23, hT'⟩ := Finset.card_eq_three.1 hTc
  have mR : ∀ u, u ∈ insert r0 T → u ∈ supp A ∧ u ≠ v ∧ u ≠ a ∧ u ≠ b ∧ u ≠ d := by
    intro u hu
    rw [hT, Finset.mem_sdiff] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    exact ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2⟩
  obtain ⟨s0, v0, a0, b0, d0⟩ := mR r0 (by simp)
  obtain ⟨s1, v1, a1, b1, d1⟩ := mR r1 (by rw [hT']; simp)
  obtain ⟨s2, v2, a2, b2, d2⟩ := mR r2 (by rw [hT']; simp)
  obtain ⟨s3, v3, a3, b3, d3⟩ := mR r3 (by rw [hT']; simp)
  have n0 : r0 ≠ r1 ∧ r0 ≠ r2 ∧ r0 ≠ r3 := by
    rw [hT'] at h0T
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h0T
    exact h0T
  obtain ⟨n01, n02, n03⟩ := n0
  have far : ∀ u, u ∈ supp A → u ≠ a → u ≠ b → u ≠ d → ¬ Nb A v u := by
    intro u _ ha hb hd h
    have := mem_nbs.2 h
    rw [hN'] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl
    exacts [ha rfl, hb rfl, hd rfl]
  refine ⟨![v, a, b, d, r0, r1, r2, r3], ?_, ?_, ?_, ma, mb, md, far _ s0 a0 b0 d0, far _ s1 a1 b1 d1,
    far _ s2 a2 b2 d2, far _ s3 a3 b3 d3⟩
  · have nd : [v, a, b, d, r0, r1, r2, r3].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or, List.nodup_nil, and_true]
      repeat' constructor
      all_goals first | assumption | exact Ne.symm (by assumption) | simp
    have e : (![v, a, b, d, r0, r1, r2, r3] : Fin 8 → ℕ) = [v, a, b, d, r0, r1, r2, r3].get := by
      funext i
      fin_cases i <;> rfl
    rw [e]
    exact List.nodup_iff_injective_get.1 nd
  · intro i
    fin_cases i
    exacts [hv, ma.right_mem, mb.right_mem, md.right_mem, s0, s1, s2, s3]
  · intro u hu
    by_cases h : u ∈ ({v, a, b, d} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
    · have : u ∈ insert r0 T := by rw [hT]; exact Finset.mem_sdiff.2 ⟨hu, h⟩
      rw [hT'] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl
      exacts [⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩]

/-- the degree in an adjacency table -/
def deg8 (B : Fin 8 → Fin 8 → Bool) (i : Fin 8) : ℕ :=
  (B i 0).toNat + (B i 1).toNat + (B i 2).toNat + (B i 3).toNat + (B i 4).toNat + (B i 5).toNat +
    (B i 6).toNat + (B i 7).toNat

theorem toNat_decide (p : Prop) [Decidable p] : (decide p).toNat = if p then 1 else 0 := by
  by_cases h : p <;> simp [h]

theorem deg8_eq (o : Oriented A) {g : Fin 8 → ℕ} (ginj : Function.Injective g)
    (gsurj : ∀ u ∈ supp A, ∃ i, g i = u) {B : Fin 8 → Fin 8 → Bool}
    (hB : ∀ i j, B i j = decide (Nb A (g i) (g j))) (i : Fin 8) : deg8 B i = deg A (g i) := by
  rw [deg_eq_card_nbs o]
  have e : nbs A (g i) = (Finset.univ.filter fun j => Nb A (g i) (g j)).map ⟨g, ginj⟩ := by
    ext u
    simp only [mem_nbs, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · intro h
      obtain ⟨j, rfl⟩ := gsurj u h.right_mem
      exact ⟨j, h, rfl⟩
    · rintro ⟨j, h, rfl⟩
      exact h
  rw [e, Finset.card_map, Finset.card_filter, Fin.sum_univ_eight]
  simp only [deg8, hB, toNat_decide]

/-! ## Copies -/

/-- the map of the numbers below 8 -/
def lift (g : Fin 8 → ℕ) (a : ℕ) : ℕ := if h : a < 8 then g ⟨a, h⟩ else 0

theorem lift_val (g : Fin 8 → ℕ) (a : Fin 8) : lift g a.val = g a := by simp [lift, a.isLt]

theorem lift_inj {g : Fin 8 → ℕ} (h : Function.Injective g) : InjBelow (lift g) 8 := by
  intro a b ha hb e
  have := h (show g ⟨a, ha⟩ = g ⟨b, hb⟩ by simpa [lift, ha, hb] using e)
  exact Fin.mk.inj_iff.1 this

theorem covers {g : Fin 8 → ℕ} {M : Fin 8 → Fin 8 → Bool} {E : List (ℕ × ℕ)}
    (arc : ∀ x ∈ A, ∃ a b, x = (g a, g b) ∧ M a b = true)
    (hME : ∀ a b : Fin 8, M a b = true → ∃ e ∈ E, (e.1 = a.val ∧ e.2 = b.val) ∨ (e.1 = b.val ∧ e.2 = a.val)) :
    Covers A (lift g) E := by
  intro x hx
  obtain ⟨a, b, rfl, hm⟩ := arc x hx
  obtain ⟨e, he, h | h⟩ := hME a b hm
  · exact ⟨e, he, Or.inl (by rw [h.1, h.2, lift_val, lift_val])⟩
  · exact ⟨e, he, Or.inr (by rw [h.1, h.2, lift_val, lift_val])⟩

theorem wE : ∀ a b : Fin 8, W a b = true →
    ∃ e ∈ U_Ladder8.E, (e.1 = a.val ∧ e.2 = b.val) ∨ (e.1 = b.val ∧ e.2 = a.val) := by decide +kernel
theorem cE : ∀ a b : Fin 8, C a b = true →
    ∃ e ∈ U_Cube.E, (e.1 = a.val ∧ e.2 = b.val) ∨ (e.1 = b.val ∧ e.2 = a.val) := by decide +kernel
theorem cFull : ∀ e ∈ U_Cube.E, ∃ a b : Fin 8, a.val = e.1 ∧ b.val = e.2 ∧ C a b = true := by decide +kernel
theorem wBound : ∀ e ∈ U_Ladder8.E, e.1 < 8 ∧ e.2 < 8 := by decide +kernel
theorem cBound : ∀ e ∈ U_Cube.E, e.1 < 8 ∧ e.2 < 8 := by decide +kernel

/-! ## The theorem -/

theorem order_eight (c : C4C A) (h8 : (supp A).card = 8) : Maps A ∨ Obstruction A := by
  obtain ⟨g, ginj, gmem, gsurj, n1, n2, n3, n4, n5, n6, n7⟩ := setup c h8
  obtain ⟨B, hB⟩ : ∃ B : Fin 8 → Fin 8 → Bool, ∀ i j, B i j = decide (Nb A (g i) (g j)) :=
    ⟨_, fun _ _ => rfl⟩
  have hs : ∀ i j, B i j = B j i := fun i j => by rw [hB, hB]; exact decide_eq_decide.2 nb_comm
  have hd : ∀ i, B i i = false := fun i => by rw [hB]; exact decide_eq_false c.oriented.not_nb_self
  have h01 : B 0 1 = true := by rw [hB]; exact decide_eq_true n1
  have h02 : B 0 2 = true := by rw [hB]; exact decide_eq_true n2
  have h03 : B 0 3 = true := by rw [hB]; exact decide_eq_true n3
  have h04 : B 0 4 = false := by rw [hB]; exact decide_eq_false n4
  have h05 : B 0 5 = false := by rw [hB]; exact decide_eq_false n5
  have h06 : B 0 6 = false := by rw [hB]; exact decide_eq_false n6
  have h07 : B 0 7 = false := by rw [hB]; exact decide_eq_false n7
  have tri : ∀ i j l, B i j = true → B j l = true → B i l = false := by
    intro i j l x y
    rw [hB] at x y ⊢
    have hxy := of_decide_eq_true x
    have hyz := of_decide_eq_true y
    apply decide_eq_false
    intro hxz
    have nxy := c.oriented.ne_of_nb hxy
    have cut3 := tri_cut c.oriented c.cubic hxy hyz hxz
    have sub : ({g i, g j, g l} : Finset ℕ) ⊆ supp A := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> exact gmem _
    have two : 2 ≤ ({g i, g j, g l} : Finset ℕ).card := by
      have := Finset.card_le_card (show ({g i, g j} : Finset ℕ) ⊆ {g i, g j, g l} by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        tauto)
      rwa [Finset.card_pair nxy] at this
    have h3 : ({g i, g j, g l} : Finset ℕ).card ≤ 3 := Finset.card_le_three
    have := c.four _ sub two (by omega)
    omega
  have h12 : B 1 2 = false := tri 1 0 2 ((hs 1 0).trans h01) h02
  have h13 : B 1 3 = false := tri 1 0 3 ((hs 1 0).trans h01) h03
  have h23 : B 2 3 = false := tri 2 0 3 ((hs 2 0).trans h02) h03
  have hBx : ∀ i j, B i j = nb (B 1 4) (B 1 5) (B 1 6) (B 1 7) (B 2 4) (B 2 5) (B 2 6) (B 2 7) (B 3 4) (B 3 5) (B 3 6) (B 3 7) (B 4 5) (B 4 6) (B 4 7) (B 5 6) (B 5 7) (B 6 7) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact hd _ | exact h01 | exact h02 | exact h03 | exact h04 | exact h05 | exact h06 | exact h07 | exact h12 | exact h13 | exact h23 | exact (hs _ _).trans h01 | exact (hs _ _).trans h02 | exact (hs _ _).trans h03 | exact (hs _ _).trans h04 | exact (hs _ _).trans h05 | exact (hs _ _).trans h06 | exact (hs _ _).trans h07 | exact (hs _ _).trans h12 | exact (hs _ _).trans h13 | exact (hs _ _).trans h23 | exact hs _ _
  have hBf : B = nb (B 1 4) (B 1 5) (B 1 6) (B 1 7) (B 2 4) (B 2 5) (B 2 6) (B 2 7) (B 3 4) (B 3 5) (B 3 6) (B 3 7) (B 4 5) (B 4 6) (B 4 7) (B 5 6) (B 5 7) (B 6 7) := funext fun i => funext fun j => hBx i j
  have dg : ∀ i, deg8 B i = 3 := fun i => (deg8_eq c.oriented ginj gsurj hB i).trans (c.cubic _ (gmem i))
  have t1 : Two (B 1 4) (B 1 5) (B 1 6) (B 1 7) := by
    have h := dg 1
    rw [hBf] at h
    have h' : 1 + 0 + 0 + 0 + (B 1 4).toNat + (B 1 5).toNat + (B 1 6).toNat + (B 1 7).toNat = 3 := h
    unfold Two
    omega
  have t2 : Two (B 2 4) (B 2 5) (B 2 6) (B 2 7) := by
    have h := dg 2
    rw [hBf] at h
    have h' : 1 + 0 + 0 + 0 + (B 2 4).toNat + (B 2 5).toNat + (B 2 6).toNat + (B 2 7).toNat = 3 := h
    unfold Two
    omega
  have t3 : Two (B 3 4) (B 3 5) (B 3 6) (B 3 7) := by
    have h := dg 3
    rw [hBf] at h
    have h' : 1 + 0 + 0 + 0 + (B 3 4).toNat + (B 3 5).toNat + (B 3 6).toNat + (B 3 7).toNat = 3 := h
    unfold Two
    omega
  have t4 : Three (B 1 4) (B 2 4) (B 3 4) (B 4 5) (B 4 6) (B 4 7) := by
    have h := dg 4
    rw [hBf] at h
    have h' : 0 + (B 1 4).toNat + (B 2 4).toNat + (B 3 4).toNat + 0 + (B 4 5).toNat + (B 4 6).toNat + (B 4 7).toNat = 3 := h
    unfold Three
    omega
  have t5 : Three (B 1 5) (B 2 5) (B 3 5) (B 4 5) (B 5 6) (B 5 7) := by
    have h := dg 5
    rw [hBf] at h
    have h' : 0 + (B 1 5).toNat + (B 2 5).toNat + (B 3 5).toNat + (B 4 5).toNat + 0 + (B 5 6).toNat + (B 5 7).toNat = 3 := h
    unfold Three
    omega
  have t6 : Three (B 1 6) (B 2 6) (B 3 6) (B 4 6) (B 5 6) (B 6 7) := by
    have h := dg 6
    rw [hBf] at h
    have h' : 0 + (B 1 6).toNat + (B 2 6).toNat + (B 3 6).toNat + (B 4 6).toNat + (B 5 6).toNat + 0 + (B 6 7).toNat = 3 := h
    unfold Three
    omega
  have t7 : Three (B 1 7) (B 2 7) (B 3 7) (B 4 7) (B 5 7) (B 6 7) := by
    have h := dg 7
    rw [hBf] at h
    have h' : 0 + (B 1 7).toNat + (B 2 7).toNat + (B 3 7).toNat + (B 4 7).toNat + (B 5 7).toNat + (B 6 7).toNat + 0 = 3 := h
    unfold Three
    omega
  have tf : triFree (nb (B 1 4) (B 1 5) (B 1 6) (B 1 7) (B 2 4) (B 2 5) (B 2 6) (B 2 7) (B 3 4) (B 3 5) (B 3 6) (B 3 7) (B 4 5) (B 4 6) (B 4 7) (B 5 6) (B 5 7) (B 6 7)) = true := triFree_of (by rw [← hBf]; exact tri)
  have hc := classify (B 1 4) (B 1 5) (B 1 6) (B 1 7) t1 (B 2 4) (B 2 5) (B 2 6) (B 2 7) t2 (B 3 4) (B 3 5) (B 3 6) (B 3 7) t3 (B 4 5) (B 4 6) (B 4 7) (B 5 6) (B 5 7) (B 6 7) t4 t5 t6 t7 tf
  obtain ⟨cert, -, hiso⟩ := List.any_eq_true.1 hc
  obtain ⟨hm, hsurj⟩ := iso_spec hiso
  rw [← hBf] at hm
  have σinj : Function.Injective (sig cert) := Finite.injective_iff_surjective.2 hsurj
  have arc : ∀ x ∈ A, ∃ a b, x = ((g ∘ sig cert) a, (g ∘ sig cert) b) ∧ model cert a b = true := by
    rintro ⟨u, w⟩ hx
    obtain ⟨i, rfl⟩ := gsurj u (fst_mem_supp hx)
    obtain ⟨j, rfl⟩ := gsurj w (snd_mem_supp hx)
    obtain ⟨a, rfl⟩ := hsurj i
    obtain ⟨b, rfl⟩ := hsurj j
    refine ⟨a, b, rfl, ?_⟩
    rw [← hm, hB]
    exact decide_eq_true (Nb.of_mem hx)
  have inj := lift_inj (ginj.comp σinj)
  cases hk : cert.1
  · have arcW : ∀ x ∈ A, ∃ a b, x = ((g ∘ sig cert) a, (g ∘ sig cert) b) ∧ W a b = true := by
      intro x hx
      obtain ⟨a, b, e, m⟩ := arc x hx
      exact ⟨a, b, e, by simpa [model, hk] using m⟩
    exact Or.inl (maps_of_universal U_Ladder8.universal c.oriented inj wBound (covers arcW wE))
  · have arcC : ∀ x ∈ A, ∃ a b, x = ((g ∘ sig cert) a, (g ∘ sig cert) b) ∧ C a b = true := by
      intro x hx
      obtain ⟨a, b, e, m⟩ := arc x hx
      exact ⟨a, b, e, by simpa [model, hk] using m⟩
    have full : ∀ e ∈ U_Cube.E, Nb A (lift (g ∘ sig cert) e.1) (lift (g ∘ sig cert) e.2) := by
      intro e he
      obtain ⟨a, b, ha, hb, m⟩ := cFull e he
      rw [← ha, ← hb, lift_val, lift_val]
      have := hm a b
      rw [hB] at this
      have mt : model cert a b = true := by simp [model, hk, m]
      exact of_decide_eq_true (this.trans mt)
    rcases U_Cube.table (dirs A (lift (g ∘ sig cert)) U_Cube.E) with ⟨f, hf, r⟩ | ⟨k, hk', pin⟩
    · exact Or.inl (maps_of_resp c.oriented inj cBound (covers arcC cE) hf r)
    · exact Or.inr (obstr c.oriented inj (covers arcC cE) full hk' pin)

/-- the base computation of order eight -/
theorem _root_.Seven.orderEight : Stmt.OrderEight := fun _ c h8 => order_eight c h8

end Seven.Tables.OrderEight
