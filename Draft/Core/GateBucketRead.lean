module

public import Draft.Core.GateModeBits

@[expose] public section

/-! # Reading exact cardinalities from ternary gate bitsets -/

namespace Seven.GateModeBits

private theorem range_at (f : Nat → Nat) {n k : Nat} (h : k < n) :
    ((List.range n).map f).getD k 0=f k := by
  simp [List.getD_eq_getElem?_getD,h]

theorem bucket_bit {top w : Nat} (ht : top.testBit w=true) (lim : Nat) (flags : List Nat) (k : Nat)
    (hk : k ≤ lim) : ((buckets top lim flags).getD k 0).testBit w=decide (flags.countP (fun x => x.testBit w)=k) := by
  induction flags generalizing k with
  | nil =>
    rw [buckets,range_at _ (by omega)]
    by_cases zero : k=0 <;> simp [zero,ht,eq_comm]
  | cons f fs ih =>
    rw [buckets,range_at _ (by omega)]
    rw [List.countP_cons]
    cases k with
    | zero =>
      change (((buckets top lim fs).getD 0 0 &&& (top ^^^ f)) ||| 0).testBit w = _
      rw [Nat.or_zero, Nat.testBit_and, Nat.testBit_xor, ht, ih 0 hk]
      cases f.testBit w <;> simp
    | succ k =>
      change (((buckets top lim fs).getD (k+1) 0 &&& (top ^^^ f)) |||
        ((buckets top lim fs).getD k 0 &&& f)).testBit w = _
      simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, ht, ih (k+1) hk, ih k (by omega)]
      cases f.testBit w <;> simp

def Allowed (r g : Nat) : Prop :=
  (r ≤ 1 ∧ g ≤ 4) ∨ (2 ≤ r ∧ g ≤ 3) ∨ (r=0 ∧ g=5) ∨ (r=0 ∧ g=6) ∨ (r=1 ∧ g=5) ∨ (r=2 ∧ g=4)

theorem budget_live (n marks runs w : Nat) (ht : (full n).testBit w=true)
    (h : Allowed ((flags n marks runs).1.countP (fun x => x.testBit w))
      ((flags n marks runs).2.countP (fun x => x.testBit w))) :
    (budget n marks runs).testBit w=true := by
  unfold Allowed at h
  simp only [budget, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, ht]
  simp (disch := decide) only [bucket_bit ht, Bool.true_xor, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not]
  omega

theorem join_bit (xs : List Nat) (w : Nat) : (join xs).testBit w=true ↔ ∃ x ∈ xs, x.testBit w=true := by
  induction xs with
  | nil => simp [join]
  | cons x xs ih => simp [join,Nat.testBit_or,Bool.or_eq_true,ih]

theorem record_bit (xs : List Nat) (w : Nat) : (records xs).testBit w=true ↔ w ∈ xs := by
  induction xs with
  | nil => simp [records]
  | cons x xs ih =>
    simp only [records, Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, List.mem_cons]
    rw [eq_comm (a := x) (b := w)]

end Seven.GateModeBits
