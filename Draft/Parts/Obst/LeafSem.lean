module

public import Draft.Parts.Obst.LeafTab

@[expose] public section

/-!
# The leaf table: meaning

* `testBit_blkF`, `prodSet_testBit`, `rsAux_testBit`: the bit sets compute what they should.
* `sub3_of`: if the bit set of a deleted leaf is contained in the bit set of the leaf, every labelling of the
  deleted leaf has a relabelling of its inner vertices that fits the whole leaf, with the same outer labels.
* `leaf_any`: for all types of the nine edges (in any order of the three spokes), some edge can be deleted.
-/
namespace Seven.Obst
open Seven

/-! ## Bits -/

theorem blkF_lt {w : ℕ} {f : ℕ → ℕ} (hf : ∀ j, f j < 2 ^ w) : ∀ n, blkF w f n < 2 ^ (w * n)
  | 0 => by simp [blkF]
  | n + 1 => by
    have ih := blkF_lt hf n
    show 2 ^ (w * n) * f n + blkF w f n < 2 ^ (w * (n + 1))
    calc 2 ^ (w * n) * f n + blkF w f n < 2 ^ (w * n) * f n + 2 ^ (w * n) := Nat.add_lt_add_left ih _
      _ = 2 ^ (w * n) * (f n + 1) := by rw [Nat.mul_succ]
      _ ≤ 2 ^ (w * n) * 2 ^ w := Nat.mul_le_mul_left _ (hf n)
      _ = 2 ^ (w * (n + 1)) := by rw [Nat.mul_succ, Nat.pow_add]

theorem testBit_blkF {w : ℕ} {f : ℕ → ℕ} (hf : ∀ j, f j < 2 ^ w) {r : ℕ} (hr : r < w) (j : ℕ) :
    ∀ n, (blkF w f n).testBit (w * j + r) = (decide (j < n) && (f j).testBit r)
  | 0 => by simp [blkF]
  | n + 1 => by
    show (2 ^ (w * n) * f n + blkF w f n).testBit (w * j + r) = _
    rw [Nat.testBit_two_pow_mul_add _ (blkF_lt hf n), testBit_blkF hf hr j n]
    split_ifs with hlt
    · have hj : j < n := by
        by_contra c
        have := Nat.mul_le_mul_left w (Nat.le_of_not_lt c)
        omega
      simp [hj, Nat.lt_succ_of_lt hj]
    · have hge : n ≤ j := by
        by_contra c
        have := Nat.mul_le_mul_left w (Nat.succ_le_of_lt (Nat.lt_of_not_le c))
        rw [Nat.mul_succ] at this
        omega
      rcases Nat.eq_or_lt_of_le hge with rfl | hgt
      · simp
      · have big := Nat.mul_le_mul_left w (Nat.succ_le_of_lt hgt)
        rw [Nat.mul_succ] at big
        have hw : w ≤ w * j + r - w * n := by omega
        have : f n < 2 ^ (w * j + r - w * n) := lt_of_lt_of_le (hf n) (Nat.pow_le_pow_right (by norm_num) hw)
        rw [Nat.testBit_lt_two_pow this]
        simp only [Bool.false_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        left; omega

theorem prodSet_testBit {ma mb mc : ℕ} (ha : ma < 2 ^ 7) {y1 y2 y3 : ℕ} (h1 : y1 < 7) (h2 : y2 < 7)
    (h3 : y3 < 7) :
    (prodSet ma mb mc).testBit (49 * y3 + (7 * y2 + y1)) = (mc.testBit y3 && (mb.testBit y2 && ma.testBit y1)) := by
  have hi : ∀ i, (if mb.testBit i then ma else 0) < 2 ^ 7 := fun i => by
    split
    · exact ha
    · exact Nat.two_pow_pos _
  have hin : blkF 7 (fun i => if mb.testBit i then ma else 0) 7 < 2 ^ 49 := blkF_lt hi 7
  have hj : ∀ j, (if mc.testBit j then blkF 7 (fun i => if mb.testBit i then ma else 0) 7 else 0) < 2 ^ 49 :=
    fun j => by
      split
      · exact hin
      · exact Nat.two_pow_pos _
  unfold prodSet
  rw [testBit_blkF hj (by omega) y3 7]
  by_cases c3 : mc.testBit y3
  · simp only [c3, ite_true, h3, decide_true, Bool.true_and]
    rw [testBit_blkF hi h1 y2 7]
    by_cases c2 : mb.testBit y2 <;> simp [c2, h2]
  · simp [c3]

theorem rsAux_testBit (c1 c2 c3 i : ℕ) : ∀ n, (rsAux c1 c2 c3 n).testBit i = true ↔
    ∃ m < n, (prodSet (ym c1 (m / 7) (m % 7)) (ym c2 (m / 7) (m % 7)) (ym c3 (m / 7) (m % 7))).testBit i = true
  | 0 => by simp [rsAux]
  | n + 1 => by
    rw [rsAux, Nat.testBit_lor, Bool.or_eq_true, rsAux_testBit c1 c2 c3 i n]
    constructor
    · rintro (⟨m, hm, h⟩ | h)
      · exact ⟨m, by omega, h⟩
      · exact ⟨n, by omega, h⟩
    · rintro ⟨m, hm, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
      · exact Or.inl ⟨m, hm, h⟩
      · exact Or.inr h

theorem ym_lt (c h k : ℕ) : ym c h k < 2 ^ 7 := Nat.mod_lt _ (by norm_num)

/-! ## Spokes -/

/-- a spoke of type c with labels h, k, p, y -/
def SpP (c : ℕ) (h k p y : Fin 7) : Prop := spB c h.val k.val p.val y.val = true

theorem ym_iff {c : ℕ} (hc : c < 64) (h k y : Fin 7) :
    (ym c h.val k.val).testBit y.val = true ↔ ∃ p : Fin 7, SpP c h k p y := by
  rw [ym_ok hc h.val h.isLt k.val k.isLt y.val y.isLt]
  unfold anyP SpP
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p, hp, h⟩
    exact ⟨⟨p, List.mem_range.1 hp⟩, h⟩
  · rintro ⟨p, h⟩
    exact ⟨p.val, List.mem_range.2 p.isLt, h⟩

/-- every labelling of the leaf with spokes u has a relabelling of the inner vertices that fits spokes t -/
def Sub3 (u1 u2 u3 t1 t2 t3 : ℕ) : Prop :=
  ∀ h k p1 p2 p3 y1 y2 y3 : Fin 7, SpP u1 h k p1 y1 → SpP u2 h k p2 y2 → SpP u3 h k p3 y3 →
    ∃ h' k' q1 q2 q3 : Fin 7, SpP t1 h' k' q1 y1 ∧ SpP t2 h' k' q2 y2 ∧ SpP t3 h' k' q3 y3

theorem sub3_of {u1 u2 u3 t1 t2 t3 : ℕ} (hu1 : u1 < 64) (hu2 : u2 < 64) (hu3 : u3 < 64) (ht1 : t1 < 64)
    (ht2 : t2 < 64) (ht3 : t3 < 64) (h : subB (rs u1 u2 u3) (rs t1 t2 t3) = true) :
    Sub3 u1 u2 u3 t1 t2 t3 := by
  intro hh k p1 p2 p3 y1 y2 y3 s1 s2 s3
  have e : (rs u1 u2 u3 ||| rs t1 t2 t3) = rs t1 t2 t3 := by simpa [subB] using h
  have m : (rs u1 u2 u3).testBit (49 * y3.val + (7 * y2.val + y1.val)) = true := by
    unfold rs
    rw [rsAux_testBit]
    refine ⟨7 * hh.val + k.val, by omega, ?_⟩
    have d1 : (7 * hh.val + k.val) / 7 = hh.val := by omega
    have d2 : (7 * hh.val + k.val) % 7 = k.val := by omega
    rw [d1, d2, prodSet_testBit (ym_lt _ _ _) y1.isLt y2.isLt y3.isLt, (ym_iff hu1 hh k y1).2 ⟨p1, s1⟩,
      (ym_iff hu2 hh k y2).2 ⟨p2, s2⟩, (ym_iff hu3 hh k y3).2 ⟨p3, s3⟩]
    rfl
  have m' : (rs t1 t2 t3).testBit (49 * y3.val + (7 * y2.val + y1.val)) = true := by
    rw [← e, Nat.testBit_lor, m, Bool.true_or]
  unfold rs at m'
  rw [rsAux_testBit] at m'
  obtain ⟨n, hn, hb⟩ := m'
  rw [prodSet_testBit (ym_lt _ _ _) y1.isLt y2.isLt y3.isLt] at hb
  simp only [Bool.and_eq_true] at hb
  obtain ⟨b3, b2, b1⟩ := hb
  have hh' : n / 7 < 7 := by omega
  have hk' : n % 7 < 7 := Nat.mod_lt _ (by norm_num)
  obtain ⟨q1, r1⟩ := (ym_iff ht1 ⟨n / 7, hh'⟩ ⟨n % 7, hk'⟩ y1).1 b1
  obtain ⟨q2, r2⟩ := (ym_iff ht2 ⟨n / 7, hh'⟩ ⟨n % 7, hk'⟩ y2).1 b2
  obtain ⟨q3, r3⟩ := (ym_iff ht3 ⟨n / 7, hh'⟩ ⟨n % 7, hk'⟩ y3).1 b3
  exact ⟨_, _, q1, q2, q3, r1, r2, r3⟩

theorem sub3_swap12 {u1 u2 u3 t1 t2 t3 : ℕ} (h : Sub3 u1 u2 u3 t1 t2 t3) : Sub3 u2 u1 u3 t2 t1 t3 := by
  intro hh k p1 p2 p3 y1 y2 y3 s1 s2 s3
  obtain ⟨h', k', q1, q2, q3, r1, r2, r3⟩ := h hh k p2 p1 p3 y2 y1 y3 s2 s1 s3
  exact ⟨h', k', q2, q1, q3, r2, r1, r3⟩

theorem sub3_swap23 {u1 u2 u3 t1 t2 t3 : ℕ} (h : Sub3 u1 u2 u3 t1 t2 t3) : Sub3 u1 u3 u2 t1 t3 t2 := by
  intro hh k p1 p2 p3 y1 y2 y3 s1 s2 s3
  obtain ⟨h', k', q1, q2, q3, r1, r2, r3⟩ := h hh k p1 p3 p2 y1 y3 y2 s1 s3 s2
  exact ⟨h', k', q1, q3, q2, r1, r3, r2⟩

/-! ## Any order of the spokes -/

/-- spoke i' of the leaf with edge j of spoke i deleted -/
def dl (i i' j x : ℕ) : ℕ := if i = i' then dele x j else x

def LeafGood (x1 x2 x3 : ℕ) : Prop :=
  ∃ i < 3, ∃ j < 3, Sub3 (dl i 0 j x1) (dl i 1 j x2) (dl i 2 j x3) x1 x2 x3

theorem code3_lt {t : ℕ} (h : t < 27) : code3 t < 64 := by unfold code3; omega

theorem dele_lt {c : ℕ} (h : c < 64) (j : ℕ) : dele c j < 64 := by
  unfold dele; split <;> omega

theorem dl_lt {x : ℕ} (h : x < 64) (i i' j : ℕ) : dl i i' j x < 64 := by
  unfold dl; split
  · exact dele_lt h j
  · exact h

theorem leaf_sorted {a b c : ℕ} (ha : a < 27) (hb : b < 27) (hc : c < 27) (hab : a ≤ b) (hbc : b ≤ c) :
    LeafGood (code3 a) (code3 b) (code3 c) := by
  have t := leaf_table ha hb hc hab hbc
  have la := code3_lt ha
  have lb := code3_lt hb
  have lc := code3_lt hc
  unfold leafOK okWith at t
  simp only [Bool.or_eq_true, or_assoc] at t
  rcases t with h | h | h | h | h | h | h | h | h
  · exact ⟨0, by norm_num, 0, by norm_num, sub3_of (dele_lt la 0) lb lc la lb lc h⟩
  · exact ⟨0, by norm_num, 1, by norm_num, sub3_of (dele_lt la 1) lb lc la lb lc h⟩
  · exact ⟨0, by norm_num, 2, by norm_num, sub3_of (dele_lt la 2) lb lc la lb lc h⟩
  · exact ⟨1, by norm_num, 0, by norm_num, sub3_of la (dele_lt lb 0) lc la lb lc h⟩
  · exact ⟨1, by norm_num, 1, by norm_num, sub3_of la (dele_lt lb 1) lc la lb lc h⟩
  · exact ⟨1, by norm_num, 2, by norm_num, sub3_of la (dele_lt lb 2) lc la lb lc h⟩
  · exact ⟨2, by norm_num, 0, by norm_num, sub3_of la lb (dele_lt lc 0) la lb lc h⟩
  · exact ⟨2, by norm_num, 1, by norm_num, sub3_of la lb (dele_lt lc 1) la lb lc h⟩
  · exact ⟨2, by norm_num, 2, by norm_num, sub3_of la lb (dele_lt lc 2) la lb lc h⟩

theorem leafGood_12 {x1 x2 x3 : ℕ} (h : LeafGood x2 x1 x3) : LeafGood x1 x2 x3 := by
  obtain ⟨i, hi, j, hj, s⟩ := h
  have s' := sub3_swap12 s
  interval_cases i
  · exact ⟨1, by norm_num, j, hj, s'⟩
  · exact ⟨0, by norm_num, j, hj, s'⟩
  · exact ⟨2, by norm_num, j, hj, s'⟩

theorem leafGood_23 {x1 x2 x3 : ℕ} (h : LeafGood x1 x3 x2) : LeafGood x1 x2 x3 := by
  obtain ⟨i, hi, j, hj, s⟩ := h
  have s' := sub3_swap23 s
  interval_cases i
  · exact ⟨0, by norm_num, j, hj, s'⟩
  · exact ⟨2, by norm_num, j, hj, s'⟩
  · exact ⟨1, by norm_num, j, hj, s'⟩

theorem leaf_any {a b c : ℕ} (ha : a < 27) (hb : b < 27) (hc : c < 27) : LeafGood (code3 a) (code3 b) (code3 c) := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;> rcases le_total a c with h3 | h3
  · exact leaf_sorted ha hb hc h1 h2
  · exact leaf_sorted ha hb hc h1 h2
  · exact leafGood_23 (leaf_sorted ha hc hb h3 h2)
  · exact leafGood_23 (leafGood_12 (leaf_sorted hc ha hb h3 h1))
  · exact leafGood_12 (leaf_sorted hb ha hc h1 h3)
  · exact leafGood_12 (leafGood_23 (leaf_sorted hb hc ha h2 h3))
  · exact leafGood_12 (leafGood_23 (leafGood_12 (leaf_sorted hc hb ha h2 h1)))
  · exact leafGood_12 (leafGood_23 (leafGood_12 (leaf_sorted hc hb ha h2 h1)))

end Seven.Obst
