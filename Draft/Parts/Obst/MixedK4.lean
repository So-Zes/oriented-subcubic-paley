module

public import Draft.Parts.Obst.MixedSpor

@[expose] public section

/-!
# The step with vertices of degree two: a chain without β end

Let A be a least graph with a vertex of degree two, R = del A (twos A), D = pairs A, and suppose R ∪ D is a
chain without β end, P ∪ Q with `FN false P x y` and `FN true Q x y`.

* `fn_k4`: R ∪ D is cubic without nontrivial cut of fewer than three arcs, so neither half is a join (the inner
  chain would be cut off by two arcs), and R ∪ D is a transitive tournament on four vertices.
* `k4_table`: on the transitive tournament, every choice of the arcs of D gives `Mix R D`, except for five
  choices (no arc, the arc ab, bc or cd, or the two arcs ab and cd).
* `Least.k4`: in the five exceptional cases, replacing each arc u w of D by the path u z w of A gives a member
  of the list inside A.

`mixedFN` proves `MixedFN`.
-/
namespace Seven.Obst
open Seven

/-! ## The structure -/

theorem Cub.no_sub {B C : Finset (ℕ × ℕ)} (c : Cub B) (hC : C ⊆ B) {v w : ℕ} (hv : v ∈ supp C)
    (hw : w ∈ supp B) (hw' : w ∉ supp C) {e1 e2 : ℕ × ℕ}
    (h : ∀ e ∈ B, e ∉ C → e ≠ e1 → e ≠ e2 → e.1 ∉ supp C ∧ e.2 ∉ supp C) : False := by
  have sub : cut B (supp C) ⊆ {e1, e2} := by
    intro e he
    rw [mem_cut] at he
    obtain ⟨heB, hx⟩ := he
    by_cases hc : e ∈ C
    · exact absurd ⟨fun _ => snd_mem_supp hc, fun _ => fst_mem_supp hc⟩ hx
    · by_cases h1 : e = e1
      · rw [h1]; exact Finset.mem_insert_self _ _
      · by_cases h2 : e = e2
        · rw [h2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · obtain ⟨k1, k2⟩ := h e heB hc h1 h2
          exact absurd ⟨fun k => absurd k k1, fun k => absurd k k2⟩ hx
  have t := c.three (supp C) (supp_mono hC) ⟨v, hv⟩ (fun e => hw' (by rw [e]; exact hw))
  have := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  rw [Finset.card_singleton] at this
  omega

theorem sq_ends {r : Bool} {a a' x y : ℕ} {e : ℕ × ℕ} (h : e ∈ square r a a' x y) :
    (e.1 = a ∨ e.1 = a' ∨ e.1 = x ∨ e.1 = y) ∧ (e.2 = a ∨ e.2 = a' ∨ e.2 = x ∨ e.2 = y) := by
  have k1 := fst_mem_supp h
  have k2 := snd_mem_supp h
  rw [supp_sq] at k1 k2
  simp only [Finset.mem_insert, Finset.mem_singleton] at k1 k2
  exact ⟨k1, k2⟩

theorem tt_sq (r : Bool) {p q u v : ℕ} (n : [p, q, u, v].Nodup) :
    ∃ a b c d : ℕ, [a, b, c, d].Nodup ∧ {(u, v)} ∪ ({(p, q)} ∪ square r p q u v) = TT a b c d := by
  cases r
  · refine ⟨u, v, p, q, ?_, ?_⟩
    · simp at n ⊢
      omega
    · ext ⟨i, j⟩; simp [square, TT]; tauto
  · refine ⟨p, q, u, v, n, ?_⟩
    ext ⟨i, j⟩; simp [square, TT]; tauto

theorem tt_gamma {u v s t : ℕ} (n : [u, v, s, t].Nodup) :
    ∃ a b c d : ℕ, [a, b, c, d].Nodup ∧ {(u, v)} ∪ GammaSet u v s t = TT a b c d := by
  refine ⟨s, u, v, t, ?_, ?_⟩
  · simp at n ⊢
    omega
  · ext ⟨i, j⟩; simp [GammaSet, TT]; tauto

/-- a chain without β end spanning a cubic graph without small cuts is a transitive tournament -/
theorem fn_k4 {P Q : Finset (ℕ × ℕ)} {x y : ℕ} (c : Cub (P ∪ Q)) (hP : FN false P x y) (hQ : FN true Q x y)
    (dd : supp P ∩ supp Q = {x, y}) : ∃ a b c d : ℕ, [a, b, c, d].Nodup ∧ P ∪ Q = TT a b c d := by
  have sep : ∀ v, v ∈ supp P → v ∈ supp Q → v = x ∨ v = y := by
    intro v h1 h2
    have : v ∈ supp P ∩ supp Q := Finset.mem_inter.2 ⟨h1, h2⟩
    rw [dd] at this
    simpa using this
  have xB : x ∈ supp (P ∪ Q) := supp_mono Finset.subset_union_left hP.low.mem_left
  rcases hP.inv.2 rfl with ⟨nxy, hPe⟩ | ⟨C, c0, c0', hC, hx, hy, -, hPe⟩
  · rcases hQ.inv.1 rfl with ⟨s, t, n, hQe⟩ | ⟨r, C', a, a', hC', hx', hy', -, hQe⟩
    · subst hQe
      rcases hPe with rfl | rfl
      · exact tt_gamma n
      · rw [← gammaSet_swap]
        refine tt_gamma ?_
        simp at n ⊢
        omega
    · rcases hC'.inv.2 rfl with ⟨naa, hCe⟩ | ⟨C'', c1, c1', hC'', h1, h1', -, hCe⟩
      · subst hQe
        rcases hCe with rfl | rfl
        · simp only [supp_singleton, Finset.mem_insert, Finset.mem_singleton, not_or] at hx' hy'
          rcases hPe with rfl | rfl
          · refine tt_sq r ?_
            simp
            omega
          · rw [← square_swap r a a' x y]
            refine tt_sq r ?_
            simp
            omega
        · simp only [supp_singleton, Finset.mem_insert, Finset.mem_singleton, not_or] at hx' hy'
          rw [← square_swap' r a a' x y]
          rcases hPe with rfl | rfl
          · refine tt_sq r ?_
            simp
            omega
          · rw [← square_swap r a' a x y]
            refine tt_sq r ?_
            simp
            omega
      · -- the inner chain of Q is a join: cut off by two arcs
        exfalso
        have sCC : supp C'' ⊆ supp C' := supp_mono (by rcases hCe with rfl | rfl <;> exact Finset.subset_union_left)
        have CQ : C' ⊆ Q := by rw [hQe]; exact Finset.subset_union_left
        have sCQ : supp C'' ⊆ supp Q := (sCC.trans (supp_mono CQ))
        have out : ∀ v, v ∈ supp C'' → v ≠ a ∧ v ≠ a' ∧ v ≠ x ∧ v ≠ y := by
          intro v hv
          refine ⟨fun e => h1 (e ▸ hv), fun e => h1' (e ▸ hv), fun e => hx' (sCC (e ▸ hv)),
            fun e => hy' (sCC (e ▸ hv))⟩
        obtain ⟨e1, e2, hCe⟩ : ∃ e1 e2 : ℕ × ℕ, C' = C'' ∪ {e1, e2} := by
          rcases hCe with h | h <;> exact ⟨_, _, h⟩
        refine c.no_sub (C := C'') (e1 := e1) (e2 := e2) ?_ hC''.low.mem_left xB (fun k => (out x k).2.2.1 rfl) ?_
        · intro e he
          exact Finset.mem_union_right _ (CQ (by rw [hCe]; exact Finset.mem_union_left _ he))
        · intro e he hc n1 n2
          rcases Finset.mem_union.1 he with hp | hq
          · constructor
            · intro k
              rcases sep _ (fst_mem_supp hp) (sCQ k) with h | h
              · exact (out _ k).2.2.1 h
              · exact (out _ k).2.2.2 h
            · intro k
              rcases sep _ (snd_mem_supp hp) (sCQ k) with h | h
              · exact (out _ k).2.2.1 h
              · exact (out _ k).2.2.2 h
          · rw [hQe, hCe] at hq
            rcases Finset.mem_union.1 hq with hq | hq
            · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with hq | hq | hq
              · exact absurd hq hc
              · exact absurd hq n1
              · exact absurd hq n2
            · obtain ⟨k1, k2⟩ := sq_ends hq
              constructor
              · intro k
                have o := out _ k
                omega
              · intro k
                have o := out _ k
                omega
  · -- P is a join: its inner chain is cut off by two arcs
    exfalso
    obtain ⟨e1, e2, hPe⟩ : ∃ e1 e2 : ℕ × ℕ, P = C ∪ {e1, e2} := by
      rcases hPe with h | h <;> exact ⟨_, _, h⟩
    have CP : C ⊆ P := by rw [hPe]; exact Finset.subset_union_left
    refine c.no_sub (C := C) (e1 := e1) (e2 := e2) (Finset.subset_union_left.trans' CP) hC.low.mem_left xB hx ?_
    intro e he hc n1 n2
    rcases Finset.mem_union.1 he with hp | hq
    · rw [hPe] at hp
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with hp | hp | hp
      · exact absurd hp hc
      · exact absurd hp n1
      · exact absurd hp n2
    · constructor
      · intro k
        rcases sep _ (supp_mono CP k) (fst_mem_supp hq) with h | h
        · exact hx (h ▸ k)
        · exact hy (h ▸ k)
      · intro k
        rcases sep _ (supp_mono CP k) (snd_mem_supp hq) with h | h
        · exact hx (h ▸ k)
        · exact hy (h ▸ k)

/-! ## The table on the transitive tournament -/

/-- an arc of D (`b = true`) needs different labels, an arc of R an arc of the tournament -/
def cndB (b : Bool) (u w : Fin 7) : Bool := if b then u != w else arcB paleyT u.val w.val

theorem cnd_use {e : ℕ × ℕ} {D : Finset (ℕ × ℕ)} {u w : Fin 7} (k : cndB (decide (e ∈ D)) u w = true) :
    (e ∉ D → paley u w) ∧ (e ∈ D → u ≠ w) := by
  constructor
  · intro h
    rw [decide_eq_false h] at k
    exact (arcB_paley u w).1 k
  · intro h
    rw [decide_eq_true h] at k
    simpa [cndB] using k

/-- the labels of a, b, c, d, coded as f a + 7 f b + 49 f c + 343 f d, for the 64 choices of D -/
def wcodes : List ℕ :=
  [0, 0, 938, 938, 1134, 1134, 1134, 1134, 0, 1491, 938, 938, 1134, 1134, 1134, 1134, 1477, 1477, 1477, 1477,
   1134, 1134, 1134, 1134, 1477, 1477, 1477, 1477, 1134, 1134, 1134, 1134, 0, 0, 840, 840, 1134, 1134, 1134,
   1134, 889, 889, 840, 840, 1134, 1134, 1134, 1134, 1477, 1477, 1477, 1477, 1134, 1134, 1134, 1134, 1477,
   1477, 1477, 1477, 1134, 1134, 1134, 1134]

def dec7 (n : ℕ) : Fin 7 × Fin 7 × Fin 7 × Fin 7 :=
  (⟨n % 7, Nat.mod_lt _ (by decide)⟩, ⟨n / 7 % 7, Nat.mod_lt _ (by decide)⟩,
   ⟨n / 49 % 7, Nat.mod_lt _ (by decide)⟩, ⟨n / 343 % 7, Nat.mod_lt _ (by decide)⟩)

def wit (b0 b1 b2 b3 b4 b5 : Bool) : Fin 7 × Fin 7 × Fin 7 × Fin 7 :=
  dec7 (wcodes.getD (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat) 0)

def okW (b0 b1 b2 b3 b4 b5 : Bool) : Bool :=
  cndB b0 (wit b0 b1 b2 b3 b4 b5).1 (wit b0 b1 b2 b3 b4 b5).2.1 &&
  cndB b1 (wit b0 b1 b2 b3 b4 b5).1 (wit b0 b1 b2 b3 b4 b5).2.2.1 &&
  cndB b2 (wit b0 b1 b2 b3 b4 b5).1 (wit b0 b1 b2 b3 b4 b5).2.2.2 &&
  cndB b3 (wit b0 b1 b2 b3 b4 b5).2.1 (wit b0 b1 b2 b3 b4 b5).2.2.1 &&
  cndB b4 (wit b0 b1 b2 b3 b4 b5).2.1 (wit b0 b1 b2 b3 b4 b5).2.2.2 &&
  cndB b5 (wit b0 b1 b2 b3 b4 b5).2.2.1 (wit b0 b1 b2 b3 b4 b5).2.2.2

/-- arcs in the order ab, ac, ad, bc, bd, cd: the labels work except in five cases -/
theorem k4_table : ∀ b0 b1 b2 b3 b4 b5 : Bool, okW b0 b1 b2 b3 b4 b5 = true ∨
    (b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧
      ((b0 = false ∧ b5 = false) ∨ (b0 = true ∧ b5 = false) ∨ (b0 = false ∧ b5 = true) ∨
        (b0 = true ∧ b5 = true))) ∨
    (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = true ∧ b4 = false ∧ b5 = false) := by
  intro b0 b1 b2 b3 b4 b5
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide +kernel

theorem okW_spec {b0 b1 b2 b3 b4 b5 : Bool} (h : okW b0 b1 b2 b3 b4 b5 = true) :
    ∃ f0 f1 f2 f3 : Fin 7, cndB b0 f0 f1 = true ∧ cndB b1 f0 f2 = true ∧ cndB b2 f0 f3 = true ∧
      cndB b3 f1 f2 = true ∧ cndB b4 f1 f3 = true ∧ cndB b5 f2 f3 = true := by
  simp only [okW, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨_, _, _, _, h0, h1, h2, h3, h4, h5⟩

/-! ## The least graph -/

variable {A : Finset (ℕ × ℕ)}

theorem Least.pair_lift (L : Least A) {u w : ℕ} (h : (u, w) ∈ pairs A) :
    ∃ z ∈ twos A, (u, w) = ends A z ∧ (u, z) ∈ A ∧ (z, w) ∈ A := by
  obtain ⟨z, hz, e⟩ := pairs_mem h
  have p := L.ends_spec (mem_twos.1 hz).2
  rw [← e] at p
  exact ⟨z, hz, e, p.2.1, p.2.2.1⟩

theorem Least.k4 (L : Least A) (hz : (twos A).Nonempty) {a b c d : ℕ} (n : [a, b, c, d].Nodup)
    (hB : del A (twos A) ∪ pairs A = TT a b c d) : False := by
  have M := L.mixMin
  have ne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simp at n
    omega
  obtain ⟨nab, nac, nad, nbc, nbd, ncd⟩ := ne
  have inA : ∀ e ∈ TT a b c d, e ∉ pairs A → e ∈ A := by
    intro e he hd
    rw [← hB] at he
    rcases Finset.mem_union.1 he with h | h
    · exact (mem_del.1 h).1
    · exact absurd h hd
  have inR : ∀ e ∈ del A (twos A), e ∈ TT a b c d := by
    intro e he; rw [← hB]; exact Finset.mem_union_left _ he
  have DT : ∀ e ∈ pairs A, e ∈ TT a b c d := by
    intro e he; rw [← hB]; exact Finset.mem_union_right _ he
  have notwo : ∀ v ∈ supp (TT a b c d), v ∉ twos A := by
    intro v hv
    rw [← hB] at hv
    exact (Finset.mem_sdiff.1 (L.supp_mixed hv)).2
  have tab : (a, b) ∈ TT a b c d := by simp [TT]
  have tac : (a, c) ∈ TT a b c d := by simp [TT]
  have tad : (a, d) ∈ TT a b c d := by simp [TT]
  have tbc : (b, c) ∈ TT a b c d := by simp [TT]
  have tbd : (b, d) ∈ TT a b c d := by simp [TT]
  have tcd : (c, d) ∈ TT a b c d := by simp [TT]
  -- a lifted vertex is not one of a, b, c, d
  have away : ∀ z ∈ twos A, z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ d := by
    intro z hz
    refine ⟨fun e => notwo z (by rw [e]; exact left_mem_supp tab) hz,
      fun e => notwo z (by rw [e]; exact right_mem_supp tab) hz,
      fun e => notwo z (by rw [e]; exact left_mem_supp tcd) hz,
      fun e => notwo z (by rw [e]; exact right_mem_supp tcd) hz⟩
  rcases k4_table (decide ((a, b) ∈ pairs A)) (decide ((a, c) ∈ pairs A)) (decide ((a, d) ∈ pairs A))
      (decide ((b, c) ∈ pairs A)) (decide ((b, d) ∈ pairs A)) (decide ((c, d) ∈ pairs A)) with
    ok | ⟨h1, h2, h3, h4, h05⟩ | ⟨h0, h1, h2, h3, h4, h5⟩
  · -- labels for all choices but five
    obtain ⟨f0, f1, f2, f3, k0, k1, k2, k3, k4, k5⟩ := okW_spec ok
    apply L.not_mix
    let g : ℕ → Fin 7 := fun v => if v = a then f0 else if v = b then f1 else if v = c then f2 else f3
    have ga : g a = f0 := by simp [g]
    have gb : g b = f1 := by simp [g, Ne.symm nab]
    have gc : g c = f2 := by simp [g, Ne.symm nac, Ne.symm nbc]
    have gd : g d = f3 := by simp [g, Ne.symm nad, Ne.symm nbd, Ne.symm ncd]
    have key : ∀ e ∈ TT a b c d, (e ∉ pairs A → paley (g e.1) (g e.2)) ∧ (e ∈ pairs A → g e.1 ≠ g e.2) := by
      intro e he
      simp only [TT, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · show (_ → paley (g a) (g b)) ∧ (_ → g a ≠ g b); rw [ga, gb]; exact cnd_use k0
      · show (_ → paley (g a) (g c)) ∧ (_ → g a ≠ g c); rw [ga, gc]; exact cnd_use k1
      · show (_ → paley (g a) (g d)) ∧ (_ → g a ≠ g d); rw [ga, gd]; exact cnd_use k2
      · show (_ → paley (g b) (g c)) ∧ (_ → g b ≠ g c); rw [gb, gc]; exact cnd_use k3
      · show (_ → paley (g b) (g d)) ∧ (_ → g b ≠ g d); rw [gb, gd]; exact cnd_use k4
      · show (_ → paley (g c) (g d)) ∧ (_ → g c ≠ g d); rw [gc, gd]; exact cnd_use k5
    exact ⟨g, fun e he => (key e (inR e he)).1 (Finset.disjoint_left.1 M.disj he),
      fun e he => (key e (DT e he)).2 he⟩
  · simp only [decide_eq_false_iff_not, decide_eq_true_eq] at h1 h2 h3 h4 h05
    have Aac := inA _ tac h1
    have Aad := inA _ tad h2
    have Abc := inA _ tbc h3
    have Abd := inA _ tbd h4
    rcases h05 with ⟨h0, h5⟩ | ⟨h0, h5⟩ | ⟨h0, h5⟩ | ⟨h0, h5⟩
    · -- no arc of D: impossible
      obtain ⟨p, hp⟩ : (pairs A).Nonempty := hz.image _
      have hT := DT p hp
      simp only [TT, Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0 hp
      · exact h1 hp
      · exact h2 hp
      · exact h3 hp
      · exact h4 hp
      · exact h5 hp
    · -- D = {ab}
      have Acd := inA _ tcd h5
      obtain ⟨z, hz2, -, Aaz, Azb⟩ := L.pair_lift h0
      obtain ⟨za, zb, zc, zd⟩ := away z hz2
      have hP : Forces false {(c, d)} c d := Forces.alpha ncd
      have hQ : Forces true ({(a, z), (z, b)} ∪ square true a b c d) c d :=
        Forces.square true (Forces.beta (by
          simp
          omega)) (by simp; omega) (by simp; omega) ncd
      refine L.free _ ?_ (Obstruction.chain hP hQ ?_)
      · intro e he
        simp [square] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      · ext v; simp [supp_sq]
    · -- D = {cd}
      have Aab := inA _ tab h0
      obtain ⟨z, hz2, -, Acz, Azd⟩ := L.pair_lift h5
      obtain ⟨za, zb, zc, zd⟩ := away z hz2
      have hP : Forces false {(a, b)} a b := Forces.alpha nab
      have hQ : Forces true ({(c, z), (z, d)} ∪ square false c d a b) a b :=
        Forces.square false (Forces.beta (by
          simp
          omega)) (by simp; omega) (by simp; omega) nab
      refine L.free _ ?_ (Obstruction.chain hP hQ ?_)
      · intro e he
        simp [square] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      · ext v; simp [supp_sq]
    · -- D = {ab, cd}
      obtain ⟨z, hz2, ez, Aaz, Azb⟩ := L.pair_lift h0
      obtain ⟨z', hz2', ez', Acz, Azd⟩ := L.pair_lift h5
      obtain ⟨za, zb, zc, zd⟩ := away z hz2
      obtain ⟨za', zb', zc', zd'⟩ := away z' hz2'
      have zz : z ≠ z' := by
        rintro rfl
        have := ez.trans ez'.symm
        simp only [Prod.mk.injEq] at this
        omega
      have hP : Forces false {(c, z'), (z', d)} c d := Forces.beta (by
          simp
          omega)
      have hQ : Forces true ({(a, z), (z, b)} ∪ square true a b c d) c d :=
        Forces.square true (Forces.beta (by
          simp
          omega)) (by simp; omega) (by simp; omega) ncd
      refine L.free _ ?_ (Obstruction.chain hP hQ ?_)
      · intro e he
        simp [square] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      · ext v; simp [supp_sq]; omega
  · -- D = {bc}
    simp only [decide_eq_false_iff_not, decide_eq_true_eq] at h0 h1 h2 h3 h4 h5
    have Aab := inA _ tab h0
    have Aac := inA _ tac h1
    have Aad := inA _ tad h2
    have Abd := inA _ tbd h4
    have Acd := inA _ tcd h5
    obtain ⟨z, hz2, -, Abz, Azc⟩ := L.pair_lift h3
    obtain ⟨za, zb, zc, zd⟩ := away z hz2
    have hP : Forces false {(b, z), (z, c)} b c := Forces.beta (by
        simp
        omega)
    have hQ : Forces true {(a, b), (a, c), (b, d), (c, d), (a, d)} b c := Forces.gamma (by
        simp
        omega)
    refine L.free _ ?_ (Obstruction.chain hP hQ ?_)
    · intro e he
      simp at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · ext v; simp; omega

/-- the case of a chain without β end -/
theorem mixedFN : MixedFN := by
  intro A L hz P Q x y hP hQ dd e
  have c : Cub (P ∪ Q) := by rw [← e]; exact L.mixMin.cub
  obtain ⟨a, b, c', d', n, hT⟩ := fn_k4 c hP hQ dd
  exact L.k4 hz n (e.trans hT)

end Seven.Obst
