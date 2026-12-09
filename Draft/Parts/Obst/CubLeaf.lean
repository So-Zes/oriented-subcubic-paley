module

public import Draft.Parts.Obst.MixedNeck
public import Draft.Parts.Arcs.Collapse

@[expose] public section

/-!
# Leaves in cubic graphs

* `Least.no_leaf`: a cubic least graph has no leaf (the leaf table gives a superfluous arc).
* `Cub.k23_leaf`: in a cubic graph without small cuts, two hubs adjacent to three ports form a leaf, as soon as
  some vertex lies outside the five.
* `leaf_lift`: a leaf of a contraction that avoids the new vertex is a leaf of the graph.
-/
namespace Seven.Obst
open Seven

theorem Least.no_leaf {A : Finset (ℕ × ℕ)} (L : Least A) (h0 : twos A = ∅) {h k : ℕ} {p y : ℕ → ℕ}
    (Lf : LeafIn A h k p y) : False :=
  L.mixMin.no_leaf (by rw [mixed_eq h0]; exact Lf)

/-- three values as a function -/
def f3 (a b c : ℕ) (i : ℕ) : ℕ := if i = 0 then a else if i = 1 then b else c

theorem f3_zero (a b c : ℕ) : f3 a b c 0 = a := rfl
theorem f3_one (a b c : ℕ) : f3 a b c 1 = b := rfl
theorem f3_two (a b c : ℕ) : f3 a b c 2 = c := rfl

theorem f3_inj {a b c : ℕ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∀ i < 3, ∀ i' < 3, f3 a b c i = f3 a b c i' → i = i' := by
  intro i hi i' hi' e
  interval_cases i <;> interval_cases i' <;> simp only [f3_zero, f3_one, f3_two] at e <;> omega

theorem nb_pr {B : Finset (ℕ × ℕ)} {a b : ℕ} (h : Nb B a b) : ∃ e ∈ B, Pr e a b := by
  rcases h with h | h
  · exact ⟨_, h, Or.inl rfl⟩
  · exact ⟨_, h, Or.inr rfl⟩

theorem pr_touch {e : ℕ × ℕ} {a b : ℕ} (h : Pr e a b) : e.1 = b ∨ e.2 = b := by
  rcases h with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem pr_touch' {e : ℕ × ℕ} {a b : ℕ} (h : Pr e a b) : e.1 = a ∨ e.2 = a := pr_touch (pr_symm h)

/-- a vertex with three known neighbours: every arc at it is one of the three -/
theorem Cub.three_arcs {B : Finset (ℕ × ℕ)} (c : Cub B) {v a b d : ℕ} {ea eb ed : ℕ × ℕ}
    (ha : ea ∈ B) (hb : eb ∈ B) (hd : ed ∈ B) (pa : Pr ea a v) (pb : Pr eb b v) (pd : Pr ed d v)
    (nab : a ≠ b) (nad : a ≠ d) (nbd : b ≠ d) :
    ∀ e ∈ B, (e.1 = v ∨ e.2 = v) → e = ea ∨ e = eb ∨ e = ed := by
  intro e he hv
  by_contra k
  let S : Finset (ℕ × ℕ) := {ea, eb, ed}
  have SB : S ⊆ B := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have eS : e ∉ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    exact k
  exact full_vertex c SB he eS hv (deg3 (c.ori.mono SB) nab nad nbd (pr_nb (pr_symm pa) (by simp [S]))
    (pr_nb (pr_symm pb) (by simp [S])) (pr_nb (pr_symm pd) (by simp [S])))

/-- a port adjacent to two hubs: its third arc -/
theorem Cub.port {B : Finset (ℕ × ℕ)} (c : Cub B) {h k q : ℕ} (hk : h ≠ k) (hq : Nb B h q) (kq : Nb B k q) :
    ∃ e ∈ B, ∃ y, Pr e y q ∧ y ≠ h ∧ y ≠ k ∧ y ≠ q ∧
      ∀ e' ∈ B, (e'.1 = q ∨ e'.2 = q) → Pr e' h q ∨ Pr e' k q ∨ e' = e := by
  obtain ⟨eh, heh, ph⟩ := nb_pr hq
  obtain ⟨ek, hek, pk⟩ := nb_pr kq
  obtain ⟨e, he, nS, y, py⟩ := third_arc c heh hek (pr_touch ph)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at nS
  have o := c.ori
  have yh : y ≠ h := by rintro rfl; exact nS.1 (pr_unique o he heh py ph)
  have yk : y ≠ k := by rintro rfl; exact nS.2 (pr_unique o he hek py pk)
  have yq : y ≠ q := by
    rintro rfl
    rcases py with rfl | rfl <;> exact c.noloop he rfl
  refine ⟨e, he, y, py, yh, yk, yq, fun e' he' ht => ?_⟩
  rcases c.three_arcs heh hek he ph pk py hk (Ne.symm yh) (Ne.symm yk) e' he' ht with r | r | r
  · left; rw [r]; exact ph
  · right; left; rw [r]; exact pk
  · right; right; exact r

/-- two hubs and three ports form a leaf -/
theorem Cub.k23_leaf {B : Finset (ℕ × ℕ)} (c : Cub B) {h k w : ℕ} {p : ℕ → ℕ} (hk : h ≠ k)
    (ph : ∀ i < 3, p i ≠ h ∧ p i ≠ k) (pinj : ∀ i < 3, ∀ i' < 3, p i = p i' → i = i')
    (adj : ∀ i < 3, Nb B h (p i) ∧ Nb B k (p i))
    (hw : w ∈ supp B) (wh : w ≠ h) (wk : w ≠ k) (wp : ∀ i < 3, w ≠ p i) :
    ∃ y, LeafIn B h k p y := by
  have port : ∀ i, i < 3 → ∃ e ∈ B, ∃ y, Pr e y (p i) ∧ y ≠ h ∧ y ≠ k ∧ y ≠ p i ∧
      ∀ e' ∈ B, (e'.1 = p i ∨ e'.2 = p i) → Pr e' h (p i) ∨ Pr e' k (p i) ∨ e' = e :=
    fun i hi => c.port hk (adj i hi).1 (adj i hi).2
  choose! e he y py yh yk yp hall using port
  have pne : ∀ i < 3, ∀ i' < 3, i ≠ i' → p i ≠ p i' := fun i hi i' hi' n q => n (pinj i hi i' hi' q)
  have hub : ∀ v, (v = h ∨ v = k) → ∀ e' ∈ B, (e'.1 = v ∨ e'.2 = v) → ∃ i < 3, Pr e' v (p i) := by
    intro v hv e' he' ht
    have nv : ∀ i < 3, Nb B v (p i) := by
      rcases hv with rfl | rfl
      · exact fun i hi => (adj i hi).1
      · exact fun i hi => (adj i hi).2
    obtain ⟨f0, hf0, q0⟩ := nb_pr (nv 0 (by norm_num))
    obtain ⟨f1, hf1, q1⟩ := nb_pr (nv 1 (by norm_num))
    obtain ⟨f2, hf2, q2⟩ := nb_pr (nv 2 (by norm_num))
    rcases c.three_arcs hf0 hf1 hf2 (pr_symm q0) (pr_symm q1) (pr_symm q2) (pne 0 (by norm_num) 1 (by norm_num)
      (by norm_num)) (pne 0 (by norm_num) 2 (by norm_num) (by norm_num))
      (pne 1 (by norm_num) 2 (by norm_num) (by norm_num)) e' he' ht with r | r | r
    · exact ⟨0, by norm_num, by rw [r]; exact q0⟩
    · exact ⟨1, by norm_num, by rw [r]; exact q1⟩
    · exact ⟨2, by norm_num, by rw [r]; exact q2⟩
  -- the five inner vertices
  let X : Finset ℕ := {h, k, p 0, p 1, p 2}
  have memX : ∀ v, v ∈ X ↔ v = h ∨ v = k ∨ ∃ i < 3, v = p i := by
    intro v
    simp only [X, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (r | r | r | r | r)
      · exact Or.inl r
      · exact Or.inr (Or.inl r)
      · exact Or.inr (Or.inr ⟨0, by norm_num, r⟩)
      · exact Or.inr (Or.inr ⟨1, by norm_num, r⟩)
      · exact Or.inr (Or.inr ⟨2, by norm_num, r⟩)
    · rintro (r | r | ⟨i, hi, r⟩)
      · exact Or.inl r
      · exact Or.inr (Or.inl r)
      · interval_cases i
        · exact Or.inr (Or.inr (Or.inl r))
        · exact Or.inr (Or.inr (Or.inr (Or.inl r)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr r)))
  have hX : h ∈ X := (memX h).2 (Or.inl rfl)
  have kX : k ∈ X := (memX k).2 (Or.inr (Or.inl rfl))
  have pX : ∀ i < 3, p i ∈ X := fun i hi => (memX _).2 (Or.inr (Or.inr ⟨i, hi, rfl⟩))
  have XB : X ⊆ supp B := by
    intro v hv
    rcases (memX v).1 hv with rfl | rfl | ⟨i, hi, rfl⟩
    · exact (adj 0 (by norm_num)).1.left_mem
    · exact (adj 0 (by norm_num)).2.left_mem
    · exact (adj i hi).1.right_mem
  have wX : w ∉ X := by
    intro hw'
    rcases (memX w).1 hw' with r | r | ⟨i, hi, r⟩
    · exact wh r
    · exact wk r
    · exact wp i hi r
  have pin : ∀ {e' : ℕ × ℕ} {a b : ℕ}, Pr e' a b → a ∈ X → b ∈ X → (e'.1 ∈ X ↔ e'.2 ∈ X) := by
    intro e' a b q ha hb
    rcases q with rfl | rfl
    · exact iff_of_true ha hb
    · exact iff_of_true hb ha
  have cutL : ∀ e' ∈ cut B X, ∃ i < 3, e' = e i ∧ y i ∉ X := by
    intro e' he'
    obtain ⟨heB, hx⟩ := mem_cut.1 he'
    obtain ⟨v, vX, ht⟩ : ∃ v ∈ X, e'.1 = v ∨ e'.2 = v := by
      by_cases h1 : e'.1 ∈ X
      · exact ⟨_, h1, Or.inl rfl⟩
      · have h2 : e'.2 ∈ X := by
          by_contra h2
          exact hx (iff_of_false h1 h2)
        exact ⟨_, h2, Or.inr rfl⟩
    rcases (memX v).1 vX with r | r | ⟨i, hi, r⟩
    · obtain ⟨i, hi, q⟩ := hub v (Or.inl r) e' heB ht
      exact absurd (pin q vX (pX i hi)) hx
    · obtain ⟨i, hi, q⟩ := hub v (Or.inr r) e' heB ht
      exact absurd (pin q vX (pX i hi)) hx
    · subst r
      rcases hall i hi e' heB ht with q | q | q
      · exact absurd (pin q hX (pX i hi)) hx
      · exact absurd (pin q kX (pX i hi)) hx
      · refine ⟨i, hi, q, fun yX => hx ?_⟩
        rw [q]
        exact pin (py i hi) yX (pX i hi)
  refine ⟨y, { hk := hk, ph := ph, pinj := pinj, yo := ?_, adj := ?_, only := ?_ }⟩
  · intro i hi
    refine ⟨yh i hi, yk i hi, fun i' hi' => ?_⟩
    by_cases ii : i = i'
    · subst ii
      exact yp i hi
    · intro eq
      have yX : y i ∈ X := eq ▸ pX i' hi'
      apply c.cut_two XB hX hw wX (e1 := e ((i + 1) % 3)) (e2 := e ((i + 2) % 3))
      intro e' he'
      obtain ⟨l, hl, rfl, hyl⟩ := cutL e' he'
      have li : l ≠ i := by
        rintro rfl
        exact hyl yX
      interval_cases i <;> interval_cases l <;>
        first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl li
  · intro i hi j hj
    interval_cases j
    · rw [lend_zero]; exact nb_pr (adj i hi).1
    · rw [lend_one]; exact nb_pr (adj i hi).2
    · rw [lend_two]; exact ⟨e i, he i hi, py i hi⟩
  · intro e' he' hin
    obtain ⟨v, hv, ht⟩ : ∃ v, InL h k p v ∧ (e'.1 = v ∨ e'.2 = v) := by
      rcases hin with r | r
      · exact ⟨_, r, Or.inl rfl⟩
      · exact ⟨_, r, Or.inr rfl⟩
    rcases hv with r | r | ⟨i, hi, r⟩
    · obtain ⟨i, hi, q⟩ := hub v (Or.inl r) e' he' ht
      subst r
      exact ⟨i, hi, 0, by norm_num, by rw [lend_zero]; exact q⟩
    · obtain ⟨i, hi, q⟩ := hub v (Or.inr r) e' he' ht
      subst r
      exact ⟨i, hi, 1, by norm_num, by rw [lend_one]; exact q⟩
    · subst r
      rcases hall i hi e' he' ht with q | q | q
      · exact ⟨i, hi, 0, by norm_num, by rw [lend_zero]; exact q⟩
      · exact ⟨i, hi, 1, by norm_num, by rw [lend_one]; exact q⟩
      · exact ⟨i, hi, 2, by norm_num, by rw [lend_two, q]; exact py i hi⟩

/-! ## Lifting a leaf through a contraction -/

section Lift
variable {A : Finset (ℕ × ℕ)} {X : Finset ℕ} {z : ℕ} {s : ℕ → Bool}

theorem newArc_pr (z : ℕ) (s : ℕ → Bool) (w : ℕ) : Pr (newArc z s w) z w := by
  unfold newArc
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem mem_collapse' {e : ℕ × ℕ} (he : e ∈ collapse A X z s) :
    (e ∈ A ∧ e.1 ∉ X ∧ e.2 ∉ X) ∨ ∃ w ∈ outers A X, e = newArc z s w := by
  rcases Finset.mem_union.1 he with h | h
  · exact Or.inl (mem_del.1 h)
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h
    exact Or.inr ⟨w, hw, rfl⟩

theorem newArc_mem {w : ℕ} (hw : w ∈ outers A X) : newArc z s w ∈ collapse A X z s :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)

/-- an arc of the contraction between two old vertices is an arc of A -/
theorem collapse_old {e : ℕ × ℕ} (he : e ∈ collapse A X z s) {a b : ℕ} (q : Pr e a b) (ha : a ≠ z)
    (hb : b ≠ z) : e ∈ A := by
  rcases mem_collapse' he with ⟨h, -, -⟩ | ⟨w, -, rfl⟩
  · exact h
  · rcases pr_pair (newArc_pr z s w) q with ⟨r, -⟩ | ⟨r, -⟩
    · exact absurd r.symm ha
    · exact absurd r.symm hb

/-- the arc of the contraction at z and w: w is an outer vertex -/
theorem collapse_new {e : ℕ × ℕ} (he : e ∈ collapse A X z s) (hz : z ∉ supp A) {w : ℕ} (q : Pr e z w) :
    w ∈ outers A X := by
  rcases mem_collapse' he with ⟨h, -, -⟩ | ⟨w', hw', rfl⟩
  · exact absurd (by rcases q with rfl | rfl; exacts [fst_mem_supp h, snd_mem_supp h]) hz
  · rcases pr_pair (newArc_pr z s w') q with ⟨-, r⟩ | ⟨r1, r2⟩
    · rw [← r]; exact hw'
    · rw [r2] at hw'; exact absurd hw' (not_mem_outers_of_fresh hz)

theorem leaf_lift (hz : z ∉ supp A) (one : ∀ w, w ∉ X → (nbs A w ∩ X).card ≤ 1) (hn : (cut A X).Nonempty)
    {h k : ℕ} {p y : ℕ → ℕ} (L : LeafIn (collapse A X z s) h k p y) (zh : z ≠ h) (zk : z ≠ k)
    (zp : ∀ i < 3, z ≠ p i) : ∃ y', LeafIn A h k p y' := by
  classical
  let B := collapse A X z s
  have suppB := supp_collapse (A := A) (X := X) (z := z) (s := s) hn
  -- the vertices of the leaf are old vertices outside X
  have inB : ∀ v, InL h k p v → v ∈ supp B := by
    rintro v (rfl | rfl | ⟨i, hi, rfl⟩)
    · obtain ⟨e, he, q⟩ := L.adj 0 (by norm_num) 0 (by norm_num)
      rw [lend_zero] at q
      exact (pr_nb q he).left_mem
    · obtain ⟨e, he, q⟩ := L.adj 0 (by norm_num) 1 (by norm_num)
      rw [lend_one] at q
      exact (pr_nb q he).left_mem
    · obtain ⟨e, he, q⟩ := L.adj i hi 0 (by norm_num)
      exact (pr_nb q he).right_mem
  have nz : ∀ v, InL h k p v → v ≠ z := by
    rintro v (rfl | rfl | ⟨i, hi, rfl⟩)
    · exact Ne.symm zh
    · exact Ne.symm zk
    · exact Ne.symm (zp i hi)
  have nX : ∀ v, InL h k p v → v ∉ X := by
    intro v hv
    have := inB v hv
    rw [suppB, Finset.mem_insert, Finset.mem_sdiff] at this
    rcases this with r | ⟨-, r⟩
    · exact absurd r (nz v hv)
    · exact r
  have inLh : InL h k p h := Or.inl rfl
  have inLk : InL h k p k := Or.inr (Or.inl rfl)
  have inLp : ∀ i < 3, InL h k p (p i) := fun i hi => Or.inr (Or.inr ⟨i, hi, rfl⟩)
  -- the neighbour in X of an outer vertex
  let ψ : ℕ → ℕ := fun w => if hw : ∃ x, x ∈ X ∧ Nb A w x then hw.choose else w
  have hψ : ∀ w ∈ outers A X, ψ w ∈ X ∧ Nb A w (ψ w) := by
    intro w hw
    obtain ⟨-, x, hx, n⟩ := mem_outers.1 hw
    have ex : ∃ x, x ∈ X ∧ Nb A w x := ⟨x, hx, n⟩
    simp only [ψ, ex, ↓reduceDIte]
    exact ex.choose_spec
  -- ports whose outer vertex is z
  have pz : ∀ i < 3, y i = z → p i ∈ outers A X := by
    intro i hi r
    obtain ⟨e, he, q⟩ := L.adj i hi 2 (by norm_num)
    rw [lend_two, r] at q
    exact collapse_new he hz q
  let y' : ℕ → ℕ := fun i => if y i = z then ψ (p i) else y i
  have y'z : ∀ i, y i = z → y' i = ψ (p i) := fun i r => by simp only [y', r, ↓reduceIte]
  have y'n : ∀ i, y i ≠ z → y' i = y i := fun i r => by simp only [y', r, ↓reduceIte]
  have lend' : ∀ i j, j < 2 → lend h k y' i j = lend h k y i j := by
    intro i j hj
    interval_cases j <;> rfl
  refine ⟨y', { hk := L.hk, ph := L.ph, pinj := L.pinj, yo := ?_, adj := ?_, only := ?_ }⟩
  · intro i hi
    by_cases r : y i = z
    · rw [y'z i r]
      have xX := (hψ _ (pz i hi r)).1
      refine ⟨fun e => nX h inLh (e ▸ xX), fun e => nX k inLk (e ▸ xX), fun i' hi' e => ?_⟩
      exact nX _ (inLp i' hi') (e ▸ xX)
    · rw [y'n i r]
      exact L.yo i hi
  · intro i hi j hj
    obtain ⟨e, he, q⟩ := L.adj i hi j hj
    by_cases j2 : j < 2
    · rw [lend' i j j2]
      refine ⟨e, collapse_old he q ?_ (nz _ (inLp i hi)), q⟩
      interval_cases j
      · exact nz _ inLh
      · exact nz _ inLk
    · have : j = 2 := by omega
      subst this
      rw [lend_two] at q ⊢
      by_cases r : y i = z
      · rw [y'z i r]
        obtain ⟨e', he', q'⟩ := nb_pr (hψ _ (pz i hi r)).2
        exact ⟨e', he', pr_symm q'⟩
      · rw [y'n i r]
        exact ⟨e, collapse_old he q r (nz _ (inLp i hi)), q⟩
  · intro e he hin
    obtain ⟨v, hv, ht⟩ : ∃ v, InL h k p v ∧ (e.1 = v ∨ e.2 = v) := by
      rcases hin with r | r
      · exact ⟨_, r, Or.inl rfl⟩
      · exact ⟨_, r, Or.inr rfl⟩
    have vX := nX v hv
    by_cases d : e.1 ∉ X ∧ e.2 ∉ X
    · have eB : e ∈ B := Finset.mem_union_left _ (mem_del.2 ⟨he, d⟩)
      obtain ⟨i, hi, j, hj, q⟩ := L.only e eB hin
      refine ⟨i, hi, j, hj, ?_⟩
      by_cases j2 : j < 2
      · rw [lend' i j j2]; exact q
      · have : j = 2 := by omega
        subst this
        rw [lend_two] at q ⊢
        have r : y i ≠ z := by
          rintro r
          rw [r] at q
          rcases q with rfl | rfl
          · exact hz (fst_mem_supp he)
          · exact hz (snd_mem_supp he)
        rw [y'n i r]
        exact q
    · -- a cut arc at the leaf vertex v
      obtain ⟨x, xX, qx⟩ : ∃ x ∈ X, Pr e x v := by
        rcases ht with r | r
        · have : e.2 ∈ X := by
            by_contra k2
            exact d ⟨r ▸ vX, k2⟩
          exact ⟨_, this, Or.inr (Prod.ext r rfl)⟩
        · have : e.1 ∈ X := by
            by_contra k1
            exact d ⟨k1, r ▸ vX⟩
          exact ⟨_, this, Or.inl (Prod.ext rfl r)⟩
      have vo : v ∈ outers A X := mem_outers.2 ⟨vX, x, xX, pr_nb (pr_symm qx) he⟩
      have nB := newArc_mem (z := z) (s := s) vo
      have hin' : InL h k p (newArc z s v).1 ∨ InL h k p (newArc z s v).2 := by
        rcases pr_touch (newArc_pr z s v) with r | r
        · rw [r]; exact Or.inl hv
        · rw [r]; exact Or.inr hv
      obtain ⟨i, hi, j, hj, q⟩ := L.only _ nB hin'
      rcases pr_pair (newArc_pr z s v) q with ⟨r1, r2⟩ | ⟨r1, -⟩
      · have j2 : j = 2 := by
          interval_cases j
          · exact absurd r1 zh
          · exact absurd r1 zk
          · rfl
        subst j2
        rw [lend_two] at r1
        refine ⟨i, hi, 2, by norm_num, ?_⟩
        rw [lend_two, y'z i r1.symm, ← r2]
        obtain ⟨xψ, nψ⟩ := hψ v vo
        have : x = ψ v := by
          apply Finset.card_le_one.1 (one v vX) x _ (ψ v) _
          · exact Finset.mem_inter.2 ⟨mem_nbs.2 (pr_nb (pr_symm qx) he), xX⟩
          · exact Finset.mem_inter.2 ⟨mem_nbs.2 nψ, xψ⟩
        rw [← this]
        exact qx
      · exact absurd r1 (zp i hi)

end Lift

end Seven.Obst
