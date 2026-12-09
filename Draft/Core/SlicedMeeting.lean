module

public import Draft.Core.SlicedCounts
public import Mathlib.Order.Basic

@[expose] public section

/-!
# Joining a dense or explicitly listed pair of boundary relations

On the finite space of possible boundary assignments, two large subsets
intersect by counting. The remaining comparisons use a nonzero bit in
the intersection of two listed words.
-/

namespace Seven.SlicedCounts

theorem tally_mono {ι : Type*} {xs : List ι} {p q : ι → Bool}
    (inc : ∀ x ∈ xs, p x = true → q x = true) : tally p xs ≤ tally q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have rest := ih (fun y hy => inc y (List.mem_cons_of_mem x hy))
    have head := inc x List.mem_cons_self
    have one : (p x).toNat ≤ (q x).toNat := by cases a : p x <;> cases b : q x <;> simp_all
    exact Nat.add_le_add one rest

theorem Qualifies.map {n m : ℕ} {p : Fin n → Bool} {small large : List ℕ}
    (h : Qualifies (List.finRange n) Fin.val p m small) (inc : ∀ w ∈ small, w ∈ large) :
    Qualifies (List.finRange n) Fin.val p m large := by
  rcases h with bound | ⟨w,hw,good⟩
  · exact Or.inl bound
  · exact Or.inr ⟨w,inc w hw,good⟩

/-- A bank word fits in the boundary space and has at least the specified number of labels. -/
def wordSize (n w : ℕ) := tally (fun i : Fin n => w.testBit i.val) (List.finRange n)

theorem Qualifies.bound {n high low : ℕ} {p : Fin n → Bool} {bank : List ℕ}
    (h : Qualifies (List.finRange n) Fin.val p high bank) (le : low ≤ high)
    (size : ∀ w ∈ bank, low ≤ wordSize n w) : low ≤ tally p (List.finRange n) := by
  rcases h with enough | ⟨w,hw,hit⟩
  · exact le.trans enough
  · exact (size w hw).trans (tally_mono hit)

structure Intersects (n rlo jlo : ℕ) (rs js : List ℕ) : Prop where
  rightSize : ∀ w ∈ rs, rlo ≤ wordSize n w
  leftSize : ∀ w ∈ js, jlo ≤ wordSize n w
  rightRange : ∀ w ∈ rs, w < 2^n
  met : ∀ r ∈ rs, ∀ j ∈ js, r &&& j ≠ 0

theorem Intersects.meet {n rlo rhi jlo jhi : ℕ} {rs js : List ℕ} {p q : Fin n → Bool}
    (bank : Intersects n rlo jlo rs js) (rBounds : rlo ≤ rhi) (jBounds : jlo ≤ jhi)
    (enoughR : n < rhi+jlo) (enoughJ : n < rlo+jhi)
    (hr : Qualifies (List.finRange n) Fin.val p rhi rs)
    (hj : Qualifies (List.finRange n) Fin.val q jhi js) : ∃ i, p i=true ∧ q i=true := by
  have smallR := hr.bound rBounds bank.rightSize
  have smallJ := hj.bound jBounds bank.leftSize
  have count (ok : n < tally p (List.finRange n)+tally q (List.finRange n)) : ∃ i, p i=true ∧ q i=true := by
    obtain ⟨i,_,c⟩ := meet_of_sum (List.finRange n) p q (by simpa only [List.length_finRange] using ok)
    exact ⟨i,c⟩
  rcases hr with large | ⟨r,rMem,pr⟩
  · exact count (by omega)
  rcases hj with large | ⟨j,jMem,qj⟩
  · exact count (by omega)
  obtain ⟨i,h⟩ := Nat.exists_testBit_of_ne_zero (bank.met r rMem j jMem)
  rw [Nat.testBit_and,Bool.and_eq_true] at h
  have lt : i<n := by
    by_contra! ge
    have bound := (bank.rightRange r rMem).trans_le (Nat.pow_le_pow_right (by decide : 0<2) ge)
    exact Bool.noConfusion ((Nat.testBit_lt_two_pow bound).symm.trans h.1)
  let v : Fin n := ⟨i,lt⟩
  exact ⟨v,pr v (List.mem_finRange v) h.1,qj v (List.mem_finRange v) h.2⟩

end Seven.SlicedCounts
