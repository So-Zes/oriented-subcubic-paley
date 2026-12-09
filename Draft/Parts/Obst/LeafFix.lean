module

public import Draft.Parts.Obst.LeafSem
public import Draft.Parts.Obst.MixedB

@[expose] public section

/-!
# Leaves in a graph with inequalities

R is a set of arcs, D a set of inequalities, R ∪ D oriented and R, D disjoint. A leaf of R ∪ D: vertices h ≠ k,
three middle vertices `p i` (i < 3), and outer vertices `y i`, such that the nine pairs h (p i), k (p i), (y i) (p i)
are joined in R ∪ D and every arc at h, k or a middle vertex joins one of the nine pairs.

* `leaf_fix`: some arc e₀ of the leaf is superfluous: a labelling that fits all arcs but e₀ can be changed at h, k
  and the middle vertices so that it fits all arcs (the leaf table).
* `MixMin.no_leaf`: hence the cubic graph with inequalities of a least graph has no leaf.
-/
namespace Seven.Obst
open Seven

/-- the labelling f fits the arc or inequality e -/
def Good (R D : Finset (ℕ × ℕ)) (f : ℕ → Fin 7) (e : ℕ × ℕ) : Prop :=
  (e ∈ R → paley (f e.1) (f e.2)) ∧ (e ∈ D → f e.1 ≠ f e.2)

/-- e joins a and b -/
def Pr (e : ℕ × ℕ) (a b : ℕ) : Prop := e = (a, b) ∨ e = (b, a)

/-- the type of the pair a b: an arc a → b of R, an arc b → a of R, or an inequality -/
def ty (R : Finset (ℕ × ℕ)) (a b : ℕ) : ℕ := if (a, b) ∈ R then 0 else if (b, a) ∈ R then 1 else 2

theorem ty_lt {R : Finset (ℕ × ℕ)} {a b : ℕ} : ty R a b < 3 := by
  unfold ty; split_ifs <;> omega

theorem relB_zero {x y : Fin 7} : relB 0 x.val y.val = true ↔ paley x y := arcB_paley x y

theorem relB_one {x y : Fin 7} : relB 1 x.val y.val = true ↔ paley y x := arcB_paley y x

theorem relB_two {x y : Fin 7} : relB 2 x.val y.val = true ↔ x ≠ y := by
  show (x.val != y.val) = true ↔ _
  rw [bne_iff_ne, ne_eq, Fin.val_inj]

theorem good_iff {R D : Finset (ℕ × ℕ)} (o : Oriented (R ∪ D)) (dj : Disjoint R D) {e : ℕ × ℕ}
    (he : e ∈ R ∪ D) {a b : ℕ} (hp : Pr e a b) (f : ℕ → Fin 7) :
    Good R D f e ↔ relB (ty R a b) (f a).val (f b).val = true := by
  rcases hp with rfl | rfl
  · by_cases hR : (a, b) ∈ R
    · have hD : (a, b) ∉ D := Finset.disjoint_left.1 dj hR
      rw [show ty R a b = 0 by simp [ty, hR], relB_zero]
      simp [Good, hR, hD]
    · have hD : (a, b) ∈ D := by simpa [hR] using he
      have hR' : (b, a) ∉ R := fun h => o _ _ he (Finset.mem_union_left _ h)
      rw [show ty R a b = 2 by simp [ty, hR, hR'], relB_two]
      simp [Good, hR, hD]
  · by_cases hR : (b, a) ∈ R
    · have hD : (b, a) ∉ D := Finset.disjoint_left.1 dj hR
      have hR' : (a, b) ∉ R := fun h => o _ _ he (Finset.mem_union_left _ h)
      rw [show ty R a b = 1 by simp [ty, hR, hR'], relB_one]
      simp [Good, hR, hD]
    · have hD : (b, a) ∈ D := by simpa [hR] using he
      have hR' : (a, b) ∉ R := fun h => o _ _ he (Finset.mem_union_left _ h)
      rw [show ty R a b = 2 by simp [ty, hR, hR'], relB_two]
      simp [Good, hR, hD, ne_comm]

theorem spP_iff {c : ℕ} {h k p y : Fin 7} : SpP c h k p y ↔
    relB (c % 4) h.val p.val = true ∧ relB (c / 4 % 4) k.val p.val = true ∧ relB (c / 16) y.val p.val = true := by
  unfold SpP spB
  simp only [Bool.and_eq_true, and_assoc]

theorem relB_three (a b : ℕ) : relB 3 a b = true := rfl

/-- the digits of a spoke with one edge deleted -/
theorem dig_dl {i0 i j0 s0 s1 s2 : ℕ} (hj : j0 < 3) (h0 : s0 < 3) (h1 : s1 < 3) (_h2 : s2 < 3) :
    dl i0 i j0 (s0 + 4 * s1 + 16 * s2) % 4 = (if i0 = i ∧ j0 = 0 then 3 else s0) ∧
    dl i0 i j0 (s0 + 4 * s1 + 16 * s2) / 4 % 4 = (if i0 = i ∧ j0 = 1 then 3 else s1) ∧
    dl i0 i j0 (s0 + 4 * s1 + 16 * s2) / 16 = (if i0 = i ∧ j0 = 2 then 3 else s2) := by
  unfold dl
  by_cases hi : i0 = i
  · interval_cases j0 <;> simp [hi, dele] <;> omega
  · simp [hi]; omega

/-- the end of pair j of spoke i other than the middle vertex: h, k or the outer vertex -/
def lend (h k : ℕ) (y : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => h
  | 1 => k
  | _ => y i

theorem lend_zero (h k : ℕ) (y : ℕ → ℕ) (i : ℕ) : lend h k y i 0 = h := rfl
theorem lend_one (h k : ℕ) (y : ℕ → ℕ) (i : ℕ) : lend h k y i 1 = k := rfl
theorem lend_two (h k : ℕ) (y : ℕ → ℕ) (i : ℕ) : lend h k y i 2 = y i := rfl

def InL (h k : ℕ) (p : ℕ → ℕ) (v : ℕ) : Prop := v = h ∨ v = k ∨ ∃ i < 3, v = p i

structure LeafIn (B : Finset (ℕ × ℕ)) (h k : ℕ) (p y : ℕ → ℕ) : Prop where
  hk : h ≠ k
  ph : ∀ i < 3, p i ≠ h ∧ p i ≠ k
  pinj : ∀ i < 3, ∀ i' < 3, p i = p i' → i = i'
  yo : ∀ i < 3, y i ≠ h ∧ y i ≠ k ∧ ∀ i' < 3, y i ≠ p i'
  adj : ∀ i < 3, ∀ j < 3, ∃ e ∈ B, Pr e (lend h k y i j) (p i)
  only : ∀ e ∈ B, InL h k p e.1 ∨ InL h k p e.2 → ∃ i < 3, ∃ j < 3, Pr e (lend h k y i j) (p i)

section
variable {B : Finset (ℕ × ℕ)} {h k : ℕ} {p y : ℕ → ℕ}

theorem LeafIn.lend_ne_p (L : LeafIn B h k p y) {i j i' : ℕ} (hi : i < 3) (hj : j < 3) (hi' : i' < 3) :
    lend h k y i j ≠ p i' := by
  obtain ⟨a1, a2⟩ := L.ph i' hi'
  obtain ⟨b1, b2, b3⟩ := L.yo i hi
  have b := b3 i' hi'
  interval_cases j <;> simp only [lend_zero, lend_one, lend_two] <;> omega

theorem LeafIn.lend_inj (L : LeafIn B h k p y) {i j j' : ℕ} (hi : i < 3) (hj : j < 3) (hj' : j' < 3)
    (e : lend h k y i j = lend h k y i j') : j = j' := by
  have a := L.hk
  obtain ⟨b1, b2, -⟩ := L.yo i hi
  interval_cases j <;> interval_cases j' <;> simp only [lend_zero, lend_one, lend_two] at e <;> omega

theorem LeafIn.pair_unique (L : LeafIn B h k p y) {e : ℕ × ℕ} {i j i' j' : ℕ} (hi : i < 3) (hj : j < 3)
    (hi' : i' < 3) (hj' : j' < 3) (pe : Pr e (lend h k y i j) (p i)) (pe' : Pr e (lend h k y i' j') (p i')) :
    i = i' ∧ j = j' := by
  rcases pe with rfl | rfl <;> rcases pe' with h2 | h2 <;> simp only [Prod.mk.injEq] at h2
  · obtain ⟨a1, a2⟩ := h2
    obtain rfl := L.pinj i hi i' hi' a2
    exact ⟨rfl, L.lend_inj hi hj hj' a1⟩
  · exact absurd h2.1 (L.lend_ne_p hi hj hi')
  · exact absurd h2.1.symm (L.lend_ne_p hi' hj' hi)
  · obtain ⟨a1, a2⟩ := h2
    obtain rfl := L.pinj i hi i' hi' a1
    exact ⟨rfl, L.lend_inj hi hj hj' a2⟩

end

theorem leaf_fix {R D : Finset (ℕ × ℕ)} (o : Oriented (R ∪ D)) (dj : Disjoint R D) {h k : ℕ} {p y : ℕ → ℕ}
    (L : LeafIn (R ∪ D) h k p y) :
    ∃ e0 ∈ R ∪ D, ∀ f : ℕ → Fin 7, (∀ e ∈ R ∪ D, e ≠ e0 → Good R D f e) →
      ∃ g : ℕ → Fin 7, ∀ e ∈ R ∪ D, Good R D g e := by
  let s : ℕ → ℕ → ℕ := fun i j => ty R (lend h k y i j) (p i)
  let c : ℕ → ℕ := fun i => s i 0 + 4 * s i 1 + 16 * s i 2
  let t : ℕ → ℕ := fun i => s i 0 + 3 * s i 1 + 9 * s i 2
  have sl : ∀ i j, s i j < 3 := fun _ _ => ty_lt
  have ct : ∀ i, code3 (t i) = c i := by
    intro i
    have := sl i 0
    have := sl i 1
    have := sl i 2
    simp only [code3, t, c]
    omega
  have tl : ∀ i, t i < 27 := by
    intro i
    have := sl i 0
    have := sl i 1
    have := sl i 2
    simp only [t]
    omega
  have dig : ∀ i, c i % 4 = s i 0 ∧ c i / 4 % 4 = s i 1 ∧ c i / 16 = s i 2 := by
    intro i
    have := sl i 0
    have := sl i 1
    have := sl i 2
    simp only [c]
    omega
  obtain ⟨i0, hi0, j0, hj0, S⟩ := leaf_any (tl 0) (tl 1) (tl 2)
  rw [ct 0, ct 1, ct 2] at S
  obtain ⟨e0, he0, pe0⟩ := L.adj i0 hi0 j0 hj0
  refine ⟨e0, he0, fun f hf => ?_⟩
  -- the labels of f fit all pairs but the deleted one
  have A : ∀ i < 3, ∀ j < 3, ¬ (i0 = i ∧ j0 = j) →
      relB (s i j) (f (lend h k y i j)).val (f (p i)).val = true := by
    intro i hi j hj n
    obtain ⟨e, he, pe⟩ := L.adj i hi j hj
    have ne : e ≠ e0 := by
      rintro rfl
      obtain ⟨a1, a2⟩ := L.pair_unique hi hj hi0 hj0 pe pe0
      exact n ⟨a1.symm, a2.symm⟩
    exact (good_iff o dj he pe f).1 (hf e he ne)
  have Bs : ∀ i < 3, SpP (dl i0 i j0 (c i)) (f h) (f k) (f (p i)) (f (y i)) := by
    intro i hi
    obtain ⟨d0, d1, d2⟩ := dig_dl (i0 := i0) (i := i) hj0 (sl i 0) (sl i 1) (sl i 2)
    rw [spP_iff, show c i = s i 0 + 4 * s i 1 + 16 * s i 2 from rfl, d0, d1, d2]
    refine ⟨?_, ?_, ?_⟩
    · split_ifs with n
      · exact relB_three _ _
      · exact A i hi 0 (by norm_num) n
    · split_ifs with n
      · exact relB_three _ _
      · exact A i hi 1 (by norm_num) n
    · split_ifs with n
      · exact relB_three _ _
      · exact A i hi 2 (by norm_num) n
  obtain ⟨h', k', q0, q1, q2, r0, r1, r2⟩ :=
    S (f h) (f k) (f (p 0)) (f (p 1)) (f (p 2)) (f (y 0)) (f (y 1)) (f (y 2))
      (Bs 0 (by norm_num)) (Bs 1 (by norm_num)) (Bs 2 (by norm_num))
  let q : ℕ → Fin 7 := fun i => if i = 0 then q0 else if i = 1 then q1 else q2
  have r : ∀ i < 3, SpP (c i) h' k' (q i) (f (y i)) := by
    intro i hi
    interval_cases i
    · exact r0
    · exact r1
    · exact r2
  -- the new labelling
  let g : ℕ → Fin 7 := fun v => if v = h then h' else if v = k then k' else if v = p 0 then q 0 else
    if v = p 1 then q 1 else if v = p 2 then q 2 else f v
  have hk := L.hk
  obtain ⟨p0h, p0k⟩ := L.ph 0 (by norm_num)
  obtain ⟨p1h, p1k⟩ := L.ph 1 (by norm_num)
  obtain ⟨p2h, p2k⟩ := L.ph 2 (by norm_num)
  have p01 : p 0 ≠ p 1 := fun e => absurd (L.pinj 0 (by norm_num) 1 (by norm_num) e) (by norm_num)
  have p02 : p 0 ≠ p 2 := fun e => absurd (L.pinj 0 (by norm_num) 2 (by norm_num) e) (by norm_num)
  have p12 : p 1 ≠ p 2 := fun e => absurd (L.pinj 1 (by norm_num) 2 (by norm_num) e) (by norm_num)
  have gh : g h = h' := by simp [g]
  have gk : g k = k' := by simp [g, hk.symm]
  have gp : ∀ i < 3, g (p i) = q i := by
    intro i hi
    interval_cases i
    · simp [g, p0h, p0k]
    · simp [g, p1h, p1k, p01.symm]
    · simp [g, p2h, p2k, p02.symm, p12.symm]
  have gout : ∀ v, ¬ InL h k p v → g v = f v := by
    intro v hv
    have v1 : v ≠ h := fun e => hv (Or.inl e)
    have v2 : v ≠ k := fun e => hv (Or.inr (Or.inl e))
    have v3 : ∀ i < 3, v ≠ p i := fun i hi e => hv (Or.inr (Or.inr ⟨i, hi, e⟩))
    simp [g, v1, v2, v3 0 (by norm_num), v3 1 (by norm_num), v3 2 (by norm_num)]
  have gy : ∀ i < 3, g (y i) = f (y i) := by
    intro i hi
    obtain ⟨b1, b2, b3⟩ := L.yo i hi
    refine gout _ ?_
    rintro (e | e | ⟨i', hi', e⟩)
    · exact b1 e
    · exact b2 e
    · exact b3 i' hi' e
  have Cg : ∀ i < 3, ∀ j < 3, relB (s i j) (g (lend h k y i j)).val (g (p i)).val = true := by
    intro i hi j hj
    have ri := r i hi
    rw [spP_iff, (dig i).1, (dig i).2.1, (dig i).2.2] at ri
    rw [gp i hi]
    interval_cases j
    · show relB (s i 0) (g h).val (q i).val = true
      rw [gh]; exact ri.1
    · show relB (s i 1) (g k).val (q i).val = true
      rw [gk]; exact ri.2.1
    · show relB (s i 2) (g (y i)).val (q i).val = true
      rw [gy i hi]; exact ri.2.2
  refine ⟨g, fun e he => ?_⟩
  by_cases hin : InL h k p e.1 ∨ InL h k p e.2
  · obtain ⟨i, hi, j, hj, pe⟩ := L.only e he hin
    exact (good_iff o dj he pe g).2 (Cg i hi j hj)
  · obtain ⟨n1, n2⟩ := not_or.1 hin
    have ne : e ≠ e0 := by
      rintro rfl
      have m : InL h k p (p i0) := Or.inr (Or.inr ⟨i0, hi0, rfl⟩)
      rcases pe0 with e | e
      · exact n2 (by rw [e]; exact m)
      · exact n1 (by rw [e]; exact m)
    have := hf e he ne
    unfold Good at this ⊢
    rw [gout _ n1, gout _ n2]
    exact this

/-- the cubic graph with inequalities of a least graph has no leaf -/
theorem MixMin.no_leaf {R D : Finset (ℕ × ℕ)} (M : MixMin R D) {h k : ℕ} {p y : ℕ → ℕ}
    (L : LeafIn (R ∪ D) h k p y) : False := by
  obtain ⟨e0, he0, fix⟩ := leaf_fix M.ori M.disj L
  apply M.nomix
  have toMix : (∃ g, ∀ e ∈ R ∪ D, Good R D g e) → Mix R D := fun ⟨g, hg⟩ =>
    ⟨g, fun e he => (hg e (Finset.mem_union_left _ he)).1 he,
      fun e he => (hg e (Finset.mem_union_right _ he)).2 he⟩
  apply toMix
  rcases Finset.mem_union.1 he0 with hR | hD
  · obtain ⟨f, hq, hd⟩ := M.minR e0 hR
    exact fix f fun e _ ne => ⟨fun eR => hq e (Finset.mem_erase.2 ⟨ne, eR⟩), fun eD => hd e eD⟩
  · obtain ⟨f, hq, hd⟩ := M.minD e0 hD
    exact fix f fun e _ ne => ⟨fun eR => hq e eR, fun eD => hd e (Finset.mem_erase.2 ⟨ne, eD⟩)⟩

end Seven.Obst
