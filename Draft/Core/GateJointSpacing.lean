module

public import Draft.Core.GateStarPlaneRead

@[expose] public section

/-!
# Spacing the bits of an exterior mask by one multiplication

When an input has at most `stride - 1` bits, its consecutive copies fit
without carrying. Of those copies, retain position `j * stride` for
every input bit `j`. The masks used for copying and retaining positions
depend only on the dimensions, so all 343 triples share them.
-/

namespace Seven.GateStar.Spacing

def stripe (stride count : Nat) : Nat :=
  Slice.copies stride 1 (2^count-1) count

def spaced (m n a : Nat) : Nat :=
  ((a % 2^m) * stripe (n-1) m) &&& stripe n m

private theorem stripe_bit {n m x y : Nat} (hx : x < m) (hy : y < n) :
    (stripe n m).testBit (x*n+y) = (1 : Nat).testBit y := by
  rw [stripe, Slice.copies_bit _ (Nat.one_lt_two_pow (by omega)) hy hx,
    Nat.testBit_two_pow_sub_one]
  simp [hx]

theorem spaced_eq {m n : Nat} (wide : m < n) (hn : 1 < n) (a : Nat) :
    spaced m n a = Slice.copies n 1 a m := by
  apply Nat.eq_of_testBit_eq
  intro i
  let x := i/n
  let y := i%n
  have hy : y < n := Nat.mod_lt _ (by omega)
  have parts : i = x*n+y := (Nat.div_add_mod' i n).symm
  have one : 1 < 2^n := Nat.one_lt_two_pow (by omega)
  rw [spaced, Nat.testBit_and]
  by_cases hx : x < m
  · rw [parts, stripe_bit hx hy, Slice.copies_bit a one hy hx]
    by_cases zero : y=0
    · rw [zero, Nat.add_zero, Nat.testBit_one_zero, Bool.and_true, Bool.and_true]
      have within : a % 2^m < 2^(n-1) :=
        Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos m)) (Nat.pow_le_pow_right (by decide) (by omega))
      have block : x*n = x*(n-1) + x := by
        calc x*n = x*((n-1)+1) := congrArg (fun k => x*k) (by omega)
             _ = _ := by rw [Nat.mul_add, Nat.mul_one]
      rw [stripe, ←copies_mul, block,
        Slice.copies_bit _ within (by omega : x < n-1) hx, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
      simp [hx]
    · have negative : (1 : Nat).testBit y = false :=
        Bool.eq_false_iff.2 (fun h => zero (Nat.testBit_one_eq_true_iff_self_eq_zero.1 h))
      simp [negative]
  · have beyond : m*n ≤ i := Nat.le_trans (Nat.mul_le_mul_right n (by omega : m ≤ x))
      (parts.symm ▸ Nat.le_add_right (x*n) y)
    have power : 2^(m*n) ≤ 2^i := Nat.pow_le_pow_right (by decide) beyond
    have clear := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Slice.copies_lt (2^m-1) one m) power)
    have absent := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Slice.copies_lt a one m) power)
    simp only [stripe, clear, Bool.and_false, absent]

/-- Read a pair from one product of the sparse first mask and the compact second mask. -/
def pair (m n a b : Nat) : Nat :=
  if n=1 then (if b.testBit 0 then a else 0)
  else if m<n then spaced m n a * (b % 2^n)
  else Slice.copies n (b % 2^n) a m

theorem pair_bit {m n x y : Nat} (a b : Nat) (hx : x < m) (hy : y < n) :
    (pair m n a b).testBit (x*n+y) = (a.testBit x && b.testBit y) := by
  by_cases unit : n=1
  · subst n
    have zy : y=0 := by omega
    subst y
    cases bit : b.testBit 0 <;> simp [pair, bit]
  · have base := Slice.copies_bit a (Nat.mod_lt b (Nat.two_pow_pos n)) hy hx
    rw [Nat.testBit_mod_two_pow] at base
    simp only [hy, decide_true, Bool.true_and] at base
    by_cases wide : m < n
    · rw [pair, ite_eq_right unit, ite_eq_left wide, spaced_eq wide (by omega), Nat.mul_comm, ←copies_mul]
      exact base
    · simpa only [pair, ite_eq_right unit, ite_eq_right wide] using base

end Seven.GateStar.Spacing
