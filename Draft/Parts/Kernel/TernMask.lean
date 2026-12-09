module

public import Draft.Parts.Basic

@[expose] public section

/-!
# Sets of digit vectors as bits of one number

A vector `c` of digits `0, 1, 2` has the index `idx3 c` (base 3, the first digit the most
significant).  `maskP P i k` is the number whose bit `idx3 c` is set exactly for the vectors `c` of length `k`
with `P (i + j) c[j]` for every `j` (`maskP_bit`): a product of sets of digits, built with `3 k` shifts and
unions (the vectors of length `k` fill a block of `3 ^ k` bits).  A table of digit vectors is then a few unions
of such numbers, which the kernel computes with its fast arithmetic on numbers.
-/
namespace Seven.Tables

/-- the index of a digit vector in base 3, the first digit the most significant -/
def idx3 : List ℕ → ℕ
  | [] => 0
  | d :: r => d * 3 ^ r.length + idx3 r

/-- one level of `maskP`: the digits `t` with `p t`, in front of the vectors of `M` -/
def stepP (p : ℕ → Bool) (k M : ℕ) : ℕ :=
  ((if p 0 then M else 0) ||| (if p 1 then M <<< 3 ^ k else 0)) ||| (if p 2 then M <<< (2 * 3 ^ k) else 0)

/-- the vectors `c` of length `k` with `P (i + j) c[j]` for every `j` -/
def maskP (P : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | i, k + 1 => stepP (P i) k (maskP P (i + 1) k)

/-- the union of a list of numbers -/
def orAll : List ℕ → ℕ
  | [] => 0
  | x :: r => x ||| orAll r

theorem idx3_lt : ∀ c : List ℕ, (∀ x ∈ c, x < 3) → idx3 c < 3 ^ c.length
  | [], _ => by simp [idx3]
  | d :: r, h => by
    have hd : d < 3 := h d (List.mem_cons_self ..)
    have hr := idx3_lt r fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [idx3, List.length_cons, Nat.pow_succ]
    have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases this with rfl | rfl | rfl <;> omega

theorem lt_pow_mono {x a b : ℕ} (h : x < 2 ^ a) (hab : a ≤ b) : x < 2 ^ b :=
  lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hab)

theorem shift_lt {M K s : ℕ} (h : M < 2 ^ K) : M <<< s < 2 ^ (K + s) := by
  rw [Nat.shiftLeft_eq, Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos s)

theorem maskP_lt (P : ℕ → ℕ → Bool) : ∀ k i, maskP P i k < 2 ^ (3 ^ k)
  | 0, _ => by simp [maskP]
  | k + 1, i => by
    have h := maskP_lt P k (i + 1)
    have e : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have z : (0 : ℕ) < 2 ^ (3 ^ (k + 1)) := Nat.two_pow_pos _
    simp only [maskP, stepP]
    refine Nat.or_lt_two_pow (Nat.or_lt_two_pow ?_ ?_) ?_
    · split
      · exact lt_pow_mono h (by omega)
      · exact z
    · split
      · exact lt_pow_mono (shift_lt h) (by omega)
      · exact z
    · split
      · exact lt_pow_mono (shift_lt h) (by omega)
      · exact z

theorem bit_high {M K n : ℕ} (h : M < 2 ^ K) (hn : K ≤ n) : M.testBit n = false :=
  Nat.testBit_lt_two_pow (lt_pow_mono h hn)

/-- the bit `d K + j` of `M` shifted by `t K`, for one block of `K` bits -/
theorem bit_block {M K j : ℕ} (h : M < 2 ^ K) (hj : j < K) (t d : ℕ) :
    (M <<< (t * K)).testBit (d * K + j) = (decide (t = d) && M.testBit j) := by
  rw [Nat.testBit_shiftLeft]
  by_cases e : t = d
  · subst e
    simp only [decide_true, Bool.true_and]
    rw [show t * K + j - t * K = j by omega]
    simp
  · simp only [e, decide_false, Bool.false_and]
    rcases Nat.lt_or_gt_of_ne e with l | l
    · have : t * K + K ≤ d * K := by
        have := Nat.mul_le_mul_right K (show t + 1 ≤ d from l)
        rwa [Nat.add_mul, Nat.one_mul] at this
      rw [bit_high h (by omega)]
      simp
    · have : d * K + K ≤ t * K := by
        have := Nat.mul_le_mul_right K (show d + 1 ≤ t from l)
        rwa [Nat.add_mul, Nat.one_mul] at this
      have : ¬ t * K ≤ d * K + j := by omega
      simp [this]

theorem bit_ite (q : Bool) (x n : ℕ) : (if q = true then x else 0).testBit n = (q && x.testBit n) := by
  cases q <;> simp

theorem bit_step {p : ℕ → Bool} {k M j d : ℕ} (h : M < 2 ^ (3 ^ k)) (hj : j < 3 ^ k) (hd : d < 3) :
    (stepP p k M).testBit (d * 3 ^ k + j) = (p d && M.testBit j) := by
  have b0 := bit_block h hj 0 d
  have b1 := bit_block h hj 1 d
  have b2 := bit_block h hj 2 d
  simp only [Nat.zero_mul, Nat.shiftLeft_zero, Nat.one_mul] at b0 b1 b2
  simp only [stepP, Nat.testBit_or, bit_ite]
  rw [b0, b1, b2]
  have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases this with rfl | rfl | rfl <;> cases p 0 <;> cases p 1 <;> cases p 2 <;> simp

theorem maskP_bit (P : ℕ → ℕ → Bool) : ∀ (c : List ℕ) (i : ℕ), (∀ x ∈ c, x < 3) →
    ((maskP P i c.length).testBit (idx3 c) = true ↔ ∀ j, j < c.length → P (i + j) (c.getD j 0) = true)
  | [], i, _ => by simp [maskP, idx3]
  | d :: r, i, h => by
    have hd : d < 3 := h d (List.mem_cons_self ..)
    have hr : ∀ x ∈ r, x < 3 := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ih := maskP_bit P r (i + 1) hr
    simp only [List.length_cons, maskP, idx3]
    rw [bit_step (maskP_lt P _ _) (idx3_lt r hr) hd, Bool.and_eq_true, ih, Nat.forall_lt_succ_left]
    simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ, Nat.add_assoc, Nat.add_comm 1]

theorem orAll_bit : ∀ {l : List ℕ} {n : ℕ}, (orAll l).testBit n = true → ∃ x ∈ l, x.testBit n = true
  | [], n, h => by simp [orAll] at h
  | x :: r, n, h => by
    simp only [orAll, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨x, List.mem_cons_self .., h⟩
    · obtain ⟨y, hy, e⟩ := orAll_bit h
      exact ⟨y, List.mem_cons_of_mem _ hy, e⟩

/-- unions of neighbours: halves the length of the list -/
def orPairs : List ℕ → List ℕ
  | x :: y :: r => (x ||| y) :: orPairs r
  | l => l

/-- the union of a list of numbers, as a balanced tree after `k` halvings (keeps the evaluation shallow) -/
def orTree : ℕ → List ℕ → ℕ
  | 0, l => orAll l
  | k + 1, l => orTree k (orPairs l)

theorem orPairs_bit : ∀ {l : List ℕ} {n z : ℕ}, z ∈ orPairs l → z.testBit n = true → ∃ x ∈ l, x.testBit n = true
  | [], _, _, h, _ => by
    change _ ∈ ([] : List ℕ) at h
    simp at h
  | [x], _, _, h, b => by
    change _ ∈ [x] at h
    rw [List.mem_singleton] at h
    exact ⟨x, List.mem_singleton_self _, h ▸ b⟩
  | x :: y :: r, _, _, h, b => by
    change _ ∈ (x ||| y) :: orPairs r at h
    rcases List.mem_cons.1 h with rfl | h
    · rw [Nat.testBit_or, Bool.or_eq_true] at b
      rcases b with b | b
      · exact ⟨x, List.mem_cons_self .., b⟩
      · exact ⟨y, List.mem_cons_of_mem _ (List.mem_cons_self ..), b⟩
    · obtain ⟨w, hw, e⟩ := orPairs_bit h b
      exact ⟨w, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw), e⟩

theorem orTree_bit : ∀ (k : ℕ) {l : List ℕ} {n : ℕ}, (orTree k l).testBit n = true → ∃ x ∈ l, x.testBit n = true
  | 0, _, _, h => orAll_bit h
  | k + 1, _, _, h => by
    obtain ⟨z, hz, b⟩ := orTree_bit k h
    exact orPairs_bit hz b

/-- every vector of length `k` with digits below 3 lies in the union `U`, if `U` contains all of `maskP` of
`fun _ _ => true` -/
theorem mem_cover {U : ℕ} {c : List ℕ} (hc : ∀ x ∈ c, x < 3)
    (h : (maskP (fun _ _ => true) 0 c.length &&& U) = maskP (fun _ _ => true) 0 c.length) :
    U.testBit (idx3 c) = true := by
  have a := (maskP_bit (fun _ _ => true) c 0 hc).2 fun _ _ => rfl
  rw [← h, Nat.testBit_and, Bool.and_eq_true] at a
  exact a.2

end Seven.Tables
