module

public import Draft.Parts.Obst.CubLeaf

@[expose] public section

/-!
# A necklace has a leaf avoiding any given vertex

`neck_avoid`: in a necklace B (cubic, without small cuts) and for every vertex w there is a leaf whose hubs and
ports differ from w.  The leaf at the β end z' lies in the half Q.  If the other half P ends with a join, the
leaf at the β end z lies in the inner part of P, disjoint from Q.  If P is a single β piece, the outer square of
Q with the β piece of P is a leaf with hubs x, y; it is disjoint from the leaf at z' unless Q has one square,
and then B is K3,3, where every vertex can be avoided.
-/
namespace Seven.Obst
open Seven

/-- the last constructor of a chain with a β end -/
theorem FB.inv2 {z : ℕ} {k : Bool} {A : Finset (ℕ × ℕ)} {x y : ℕ} (h : FB z k A x y) :
    (k = false → x ≠ y ∧ (([x, y, z].Nodup ∧ (A = {(x, z), (z, y)} ∨ A = {(y, z), (z, x)})) ∨
      ∃ A0 a a', FB z true A0 a a' ∧ x ∉ supp A0 ∧ y ∉ supp A0 ∧ A0 ⊆ A)) ∧
    (k = true → x ≠ y ∧ ∃ s A0 a a', FB z false A0 a a' ∧ x ∉ supp A0 ∧ y ∉ supp A0 ∧
      A = A0 ∪ Seven.square s a a' x y) := by
  induction h with
  | beta h =>
    refine ⟨fun _ => ⟨by simp at h; omega, Or.inl ⟨h, Or.inl rfl⟩⟩, fun e => by cases e⟩
  | @square s A a a' b b' h0 hb hb' hn _ =>
    exact ⟨fun e => absurd e (by decide), fun _ => ⟨hn, s, A, a, a', h0, hb, hb', rfl⟩⟩
  | @join A x x' y y' h0 hy hy' hn _ =>
    exact ⟨fun _ => ⟨hn, Or.inr ⟨A, x, x', h0, hy, hy', Finset.subset_union_left⟩⟩, fun e => by cases e⟩
  | @swap k A x y _ ih =>
    refine ⟨fun e => ?_, fun e => ?_⟩
    · obtain ⟨n0, ih1⟩ := ih.1 e
      refine ⟨Ne.symm n0, ?_⟩
      rcases ih1 with ⟨n, r | r⟩ | ⟨A0, a, a', h0, h1, h2, h3⟩
      · left; exact ⟨by simp at n ⊢; omega, Or.inr r⟩
      · left; exact ⟨by simp at n ⊢; omega, Or.inl r⟩
      · exact Or.inr ⟨A0, a, a', h0, h2, h1, h3⟩
    · obtain ⟨n, s, A0, a, a', h0, h1, h2, r⟩ := ih.2 e
      exact ⟨Ne.symm n, s, A0, a, a', h0, h2, h1, by rw [r, square_swap]⟩

theorem sq_nb {S : Finset (ℕ × ℕ)} {r : Bool} {u u' b b' : ℕ} (sq : square r u u' b b' ⊆ S) :
    Nb S u b ∧ Nb S u b' ∧ Nb S u' b ∧ Nb S u' b' := by
  rw [square_eq_sa] at sq
  exact ⟨pr_nb (pr_sa r u b) (sq (by simp)), pr_nb (pr_sa r u b') (sq (by simp)),
    pr_nb (pr_sa r u' b) (sq (by simp)), pr_nb (pr_sa r u' b') (sq (by simp))⟩

theorem nd3 {a b c : ℕ} (h : [a, b, c].Nodup) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  simp at h; omega

theorem nd5 {a b c d e : ℕ} (h : [a, b, c, d, e].Nodup) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e := by
  simp at h; omega

theorem mk6 {a b c d e f : ℕ} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e) (af : a ≠ f) (bc : b ≠ c)
    (bd : b ≠ d) (be : b ≠ e) (bf : b ≠ f) (cd : c ≠ d) (ce : c ≠ e) (cf : c ≠ f) (de : d ≠ e) (df : d ≠ f)
    (ef : e ≠ f) : [a, b, c, d, e, f].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
  exact ⟨⟨ab, ac, ad, ae, af⟩, ⟨bc, bd, be, bf⟩, ⟨cd, ce, cf⟩, ⟨de, df⟩, ef, not_false⟩

local macro "ne_tac" : tactic => `(tactic| first | assumption | (apply Ne.symm; assumption))

/-- a leaf whose hubs and ports avoid w -/
def Avoid (B : Finset (ℕ × ℕ)) (w : ℕ) : Prop :=
  ∃ h k : ℕ, ∃ p y : ℕ → ℕ, LeafIn B h k p y ∧ w ≠ h ∧ w ≠ k ∧ ∀ i < 3, w ≠ p i

theorem Cub.avoid {B : Finset (ℕ × ℕ)} (c : Cub B) {h k a b d w0 w : ℕ} (nd : [h, k, a, b, d, w0].Nodup)
    (hw : w0 ∈ supp B) (ha : Nb B h a) (hb : Nb B h b) (hd : Nb B h d) (ka : Nb B k a) (kb : Nb B k b)
    (kd : Nb B k d) (wh : w ≠ h) (wk : w ≠ k) (wa : w ≠ a) (wb : w ≠ b) (wd : w ≠ d) : Avoid B w := by
  have hk : h ≠ k := by rintro rfl; simp at nd
  have h1 : h ≠ a := by rintro rfl; simp at nd
  have h2 : h ≠ b := by rintro rfl; simp at nd
  have h3 : h ≠ d := by rintro rfl; simp at nd
  have h4 : h ≠ w0 := by rintro rfl; simp at nd
  have k1 : k ≠ a := by rintro rfl; simp at nd
  have k2 : k ≠ b := by rintro rfl; simp at nd
  have k3 : k ≠ d := by rintro rfl; simp at nd
  have k4 : k ≠ w0 := by rintro rfl; simp at nd
  have ab : a ≠ b := by rintro rfl; simp at nd
  have ad : a ≠ d := by rintro rfl; simp at nd
  have a4 : a ≠ w0 := by rintro rfl; simp at nd
  have bd : b ≠ d := by rintro rfl; simp at nd
  have b4 : b ≠ w0 := by rintro rfl; simp at nd
  have d4 : d ≠ w0 := by rintro rfl; simp at nd
  obtain ⟨y, L⟩ := c.k23_leaf (p := f3 a b d) (w := w0) hk
    (fun i hi => by interval_cases i <;> exact ⟨Ne.symm ‹_›, Ne.symm ‹_›⟩) (f3_inj ab ad bd)
    (fun i hi => by interval_cases i <;> exact ⟨‹_›, ‹_›⟩) hw (Ne.symm h4) (Ne.symm k4)
    (fun i hi => by interval_cases i <;> exact Ne.symm ‹_›)
  exact ⟨h, k, f3 a b d, y, L, wh, wk, fun i hi => by interval_cases i <;> assumption⟩

theorem neck_avoid {B : Finset (ℕ × ℕ)} (c : Cub B) (hn : Necklace B) (w : ℕ) : Avoid B w := by
  obtain ⟨P, Q, x, y, z, z', hP, hQ, d, hB⟩ := hn
  have PB : P ⊆ B := by
    rcases hB with rfl | rfl <;> exact Finset.subset_union_left.trans Finset.subset_union_left
  have QB : Q ⊆ B := by
    rcases hB with rfl | rfl <;> exact Finset.subset_union_right.trans Finset.subset_union_left
  have zz : Nb B z z' := by
    rcases hB with rfl | rfl
    · exact Nb.of_mem (by simp)
    · exact Nb.of_mem' (by simp)
  have d' : supp Q ∩ supp P = {x, y} := by rw [Finset.inter_comm]; exact d
  have zQ : z ∉ supp Q := hP.not_other d
  have zP : z' ∉ supp P := hQ.not_other d'
  have zB : z ∈ supp B := zz.left_mem
  have zB' : z' ∈ supp B := zz.right_mem
  have PQ : ∀ t ∈ supp P, t ∈ supp Q → t = x ∨ t = y := by
    intro t h1 h2
    have : t ∈ supp P ∩ supp Q := Finset.mem_inter.2 ⟨h1, h2⟩
    rw [d] at this
    simpa using this
  -- the leaf at the end z'
  obtain ⟨r, u, u', b, b', nd, a1, a2, sq⟩ := hQ.leafy.1 rfl
  obtain ⟨s1, s2, s3, s4⟩ := sq_nb (sq.trans QB)
  have inQ : ∀ t, (t = u ∨ t = u' ∨ t = z' ∨ t = b ∨ t = b') → t ∈ supp Q := by
    have sb := supp_mono sq (show b ∈ supp (square r u u' b b') by rw [supp_sq]; simp)
    have sb' := supp_mono sq (show b' ∈ supp (square r u u' b b') by rw [supp_sq]; simp)
    rintro t (rfl | rfl | rfl | rfl | rfl)
    · exact left_mem_supp a1
    · exact right_mem_supp a2
    · exact right_mem_supp a1
    · exact sb
    · exact sb'
  by_cases wQ : w ≠ u ∧ w ≠ u' ∧ w ≠ z' ∧ w ≠ b ∧ w ≠ b'
  · have nd6 : [u, u', z', b, b', z].Nodup := by
      have F : ∀ t, (t = u ∨ t = u' ∨ t = z' ∨ t = b ∨ t = b') → t ≠ z := fun t ht e => zQ (e ▸ inQ t ht)
      have g1 := F u (Or.inl rfl)
      have g2 := F u' (Or.inr (Or.inl rfl))
      have g3 := F z' (Or.inr (Or.inr (Or.inl rfl)))
      have g4 := F b (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      have g5 := F b' (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := nd5 nd
      apply mk6 <;> ne_tac
    obtain ⟨w1, w2, w3, w4, w5⟩ := wQ
    exact c.avoid nd6 zB (Nb.of_mem (QB a1)) s1 s2 (Nb.of_mem' (QB a2)) s3 s4 w1 w2 w3 w4 w5
  have wQ' : w ∈ supp Q := by
    by_contra k
    apply wQ
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> apply k <;> apply inQ <;> simp
  obtain ⟨-, hP'⟩ := hP.inv2.1 rfl
  rcases hP' with ⟨ndP, hPe⟩ | ⟨A0, a, a', h0, xA, yA, A0P⟩
  · -- P is a β piece: the outer square of Q
    have xz : Nb B x z ∧ Nb B y z := by
      rcases hPe with rfl | rfl
      · exact ⟨Nb.of_mem (PB (by simp)), Nb.of_mem' (PB (by simp))⟩
      · exact ⟨Nb.of_mem' (PB (by simp)), Nb.of_mem (PB (by simp))⟩
    obtain ⟨xy, s, Q0, a, a', h0, xQ0, yQ0, rfl⟩ := hQ.inv2.2 rfl
    obtain ⟨q1, q2, q3, q4⟩ := sq_nb ((Finset.subset_union_right (s₁ := Q0)).trans QB)
    have Q0Q : Q0 ⊆ Q0 ∪ square s a a' x y := Finset.subset_union_left
    have aQ0 := h0.mem
    have zQ0 := h0.mid_mem
    obtain ⟨za, za', -⟩ := h0.mid
    obtain ⟨aa', -⟩ := h0.inv2.1 rfl
    have zn : ∀ t ∈ supp Q0, t ≠ z := fun t ht e => zQ (e ▸ supp_mono Q0Q ht)
    have xn : ∀ t ∈ supp Q0, t ≠ x := fun t ht e => xQ0 (e ▸ ht)
    have yn : ∀ t ∈ supp Q0, t ≠ y := fun t ht e => yQ0 (e ▸ ht)
    have n1 := zn a aQ0.1
    have n2 := zn a' aQ0.2
    have n3 := zn z' zQ0
    have n4 := xn a aQ0.1
    have n5 := xn a' aQ0.2
    have n6 := xn z' zQ0
    have n7 := yn a aQ0.1
    have n8 := yn a' aQ0.2
    have n9 := yn z' zQ0
    obtain ⟨-, xz1, xz2⟩ := nd3 ndP
    by_cases w2 : w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ w ≠ a ∧ w ≠ a'
    · obtain ⟨w1, w2, w3, w4, w5⟩ := w2
      have nd6 : [x, y, z, a, a', z'].Nodup := by apply mk6 <;> ne_tac
      exact c.avoid nd6 zB' xz.1 q1.symm q3.symm xz.2 q2.symm q4.symm w1 w2 w3 w4 w5
    obtain ⟨-, hQ0⟩ := h0.inv2.1 rfl
    rcases hQ0 with ⟨ndQ, hQe⟩ | ⟨Q1, e, e', h1, aQ1, aQ1', Q1Q0⟩
    · -- K3,3
      have az : Nb B a z' ∧ Nb B a' z' := by
        rcases hQe with rfl | rfl
        · exact ⟨Nb.of_mem (QB (Q0Q (by simp))), Nb.of_mem' (QB (Q0Q (by simp)))⟩
        · exact ⟨Nb.of_mem' (QB (Q0Q (by simp))), Nb.of_mem (QB (Q0Q (by simp)))⟩
      obtain ⟨-, az1, az2⟩ := nd3 ndQ
      simp only [not_and_or, not_not] at w2
      rcases w2 with e | e | e | e | e
      · exact c.avoid (h := y) (k := z') (a := z) (b := a) (d := a') (w0 := x) (by apply mk6 <;> ne_tac)
          xz.1.left_mem xz.2 q2.symm q4.symm zz.symm az.1.symm az.2.symm (by rw [e]; ne_tac) (by rw [e]; ne_tac)
          (by rw [e]; ne_tac) (by rw [e]; ne_tac) (by rw [e]; ne_tac)
      · exact c.avoid (h := x) (k := z') (a := z) (b := a) (d := a') (w0 := y) (by apply mk6 <;> ne_tac)
          xz.2.left_mem xz.1 q1.symm q3.symm zz.symm az.1.symm az.2.symm (by rw [e]; ne_tac) (by rw [e]; ne_tac)
          (by rw [e]; ne_tac) (by rw [e]; ne_tac) (by rw [e]; ne_tac)
      · exact c.avoid (h := a) (k := a') (a := x) (b := y) (d := z') (w0 := z) (by apply mk6 <;> ne_tac)
          zB q1 q2 az.1 q3 q4 az.2 (by rw [e]; ne_tac) (by rw [e]; ne_tac) (by rw [e]; ne_tac) (by rw [e]; ne_tac)
          (by rw [e]; ne_tac)
      · exact c.avoid (h := z) (k := a') (a := x) (b := y) (d := z') (w0 := a) (by apply mk6 <;> ne_tac)
          q1.left_mem xz.1.symm xz.2.symm zz q3 q4 az.2 (by rw [e]; ne_tac) (by rw [e]; ne_tac)
          (by rw [e]; ne_tac) (by rw [e]; ne_tac) (by rw [e]; ne_tac)
      · exact c.avoid (h := z) (k := a) (a := x) (b := y) (d := z') (w0 := a') (by apply mk6 <;> ne_tac)
          q3.left_mem xz.1.symm xz.2.symm zz q1 q2 az.1 (by rw [e]; ne_tac) (by rw [e]; ne_tac)
          (by rw [e]; ne_tac) (by rw [e]; ne_tac) (by rw [e]; ne_tac)
    · -- Q has at least two squares: the leaf at z' inside Q1
      obtain ⟨r1, v, v', c1, c1', nd1, b1, b2, sq1⟩ := h1.leafy.1 rfl
      have QQ1 : Q1 ⊆ Q0 ∪ square s a a' x y := Q1Q0.trans Q0Q
      obtain ⟨t1, t2, t3, t4⟩ := sq_nb (sq1.trans (QQ1.trans QB))
      have m : ∀ t, (t = v ∨ t = v' ∨ t = z' ∨ t = c1 ∨ t = c1') → t ∈ supp Q1 := by
        have sb := supp_mono sq1 (show c1 ∈ supp (square r1 v v' c1 c1') by rw [supp_sq]; simp)
        have sb' := supp_mono sq1 (show c1' ∈ supp (square r1 v v' c1 c1') by rw [supp_sq]; simp)
        rintro t (rfl | rfl | rfl | rfl | rfl)
        · exact left_mem_supp b1
        · exact right_mem_supp b2
        · exact right_mem_supp b1
        · exact sb
        · exact sb'
      have far : ∀ t, (t = v ∨ t = v' ∨ t = z' ∨ t = c1 ∨ t = c1') → t ≠ w := by
        intro t ht e
        have tQ1 := m t ht
        have tQ0 := supp_mono Q1Q0 tQ1
        simp only [not_and_or, not_not] at w2
        rcases w2 with rfl | rfl | rfl | rfl | rfl
        · exact xn t tQ0 e
        · exact yn t tQ0 e
        · exact zn t tQ0 e
        · exact aQ1 (e ▸ tQ1)
        · exact aQ1' (e ▸ tQ1)
      have nd6 : [v, v', z', c1, c1', z].Nodup := by
        have F : ∀ t, (t = v ∨ t = v' ∨ t = z' ∨ t = c1 ∨ t = c1') → t ≠ z :=
          fun t ht => zn t (supp_mono Q1Q0 (m t ht))
        have g1 := F v (Or.inl rfl)
        have g2 := F v' (Or.inr (Or.inl rfl))
        have g3 := F z' (Or.inr (Or.inr (Or.inl rfl)))
        have g4 := F c1 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        have g5 := F c1' (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := nd5 nd1
        apply mk6 <;> ne_tac
      exact c.avoid nd6 zB (Nb.of_mem (QB (QQ1 b1))) t1 t2 (Nb.of_mem' (QB (QQ1 b2))) t3 t4
        (Ne.symm (far v (by simp))) (Ne.symm (far v' (by simp))) (Ne.symm (far z' (by simp)))
        (Ne.symm (far c1 (by simp))) (Ne.symm (far c1' (by simp)))
  · -- P ends with a join: the leaf at z inside A0
    obtain ⟨r1, v, v', c1, c1', nd1, b1, b2, sq1⟩ := h0.leafy.1 rfl
    obtain ⟨t1, t2, t3, t4⟩ := sq_nb (sq1.trans (A0P.trans PB))
    have m : ∀ t, (t = v ∨ t = v' ∨ t = z ∨ t = c1 ∨ t = c1') → t ∈ supp A0 := by
      have sb := supp_mono sq1 (show c1 ∈ supp (square r1 v v' c1 c1') by rw [supp_sq]; simp)
      have sb' := supp_mono sq1 (show c1' ∈ supp (square r1 v v' c1 c1') by rw [supp_sq]; simp)
      rintro t (rfl | rfl | rfl | rfl | rfl)
      · exact left_mem_supp b1
      · exact right_mem_supp b2
      · exact right_mem_supp b1
      · exact sb
      · exact sb'
    have far : ∀ t, (t = v ∨ t = v' ∨ t = z ∨ t = c1 ∨ t = c1') → t ≠ w := by
      intro t ht e
      have tA := m t ht
      rcases PQ t (supp_mono A0P tA) (e ▸ wQ') with rfl | rfl
      · exact xA tA
      · exact yA tA
    have nd6 : [v, v', z, c1, c1', z'].Nodup := by
      have F : ∀ t, (t = v ∨ t = v' ∨ t = z ∨ t = c1 ∨ t = c1') → t ≠ z' :=
        fun t ht e => zP (e ▸ supp_mono A0P (m t ht))
      have g1 := F v (Or.inl rfl)
      have g2 := F v' (Or.inr (Or.inl rfl))
      have g3 := F z (Or.inr (Or.inr (Or.inl rfl)))
      have g4 := F c1 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      have g5 := F c1' (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := nd5 nd1
      apply mk6 <;> ne_tac
    exact c.avoid nd6 zB' (Nb.of_mem (PB (A0P b1))) t1 t2 (Nb.of_mem' (PB (A0P b2))) t3 t4
      (Ne.symm (far v (by simp))) (Ne.symm (far v' (by simp))) (Ne.symm (far z (by simp)))
      (Ne.symm (far c1 (by simp))) (Ne.symm (far c1' (by simp)))

end Seven.Obst
