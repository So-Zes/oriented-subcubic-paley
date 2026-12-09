module

public import Draft.Core.GateFastProducts

@[expose] public section

/-!
# Joining two grids of exterior inputs along the first coordinate

The first block contains the pairs with first coordinate below `m`.
The next block uses the remaining bits of that same coordinate mask.
Only the low `m*n` bits of the first product can contribute to the join.
-/

namespace Seven.GateStar.Masks

def Product.append {m k n : Nat} (left : Product m n) (right : Product k n) :
    Product (m+k) n where
  eval a b := (left.eval a b % 2^(m*n)) ||| (right.eval (a >>> m) b <<< (m*n))
  bit := by
    intro a b x y hx hy
    rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    by_cases first : x < m
    · have block := Nat.mul_le_mul_right n (show x+1 ≤ m from first)
      rw [Nat.succ_mul] at block
      have below : x*n+y < m*n := by omega
      have outside : ¬ x*n+y ≥ m*n := by omega
      simp only [decide_eq_true below, decide_eq_false outside, Bool.true_and,
        Bool.false_and, Bool.or_false]
      exact left.bit a b first hy
    · have lower := Nat.mul_le_mul_right n (Nat.le_of_not_gt first)
      have above : x*n+y ≥ m*n := by omega
      have outside : ¬ x*n+y < m*n := by omega
      have coordinate : x*n+y - m*n = (x-m)*n+y := by
        rw [Nat.mul_sub_right_distrib]
        omega
      have across : x-m < k := by omega
      have offset : m+(x-m) = x := by omega
      simp only [decide_eq_false outside, decide_eq_true above, Bool.false_and,
        Bool.true_and, Bool.false_or, coordinate, right.bit _ _ across hy,
        Nat.testBit_shiftRight, offset]

end Seven.GateStar.Masks
