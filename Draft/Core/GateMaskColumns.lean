module

public import Draft.Core.GatePieces
public import Draft.Core.PaletteBridge
public import Draft.Core.GateDigits

@[expose] public section

/-!
# The three local masks of a numbered gate

The direction of a mark is read at its central arm. A run contributes the
two outer colours in the order of its internal path. Its two contacts always
have opposite senses. The rows are indexed by the endpoints of the reduced
arc, whose order is reversed on the path through the actual arms.
-/

namespace Seven.GateTable

def signed (s : Bool) (w : Fin 7) : ℕ := w.val + 7 * s.toNat

def paired (u v : Fin 7) : ℕ := 7 * u.val + v.val

theorem tip_bit : ∀ (x w : Fin 7) (s : Bool),
    tips[x.val]!.testBit (signed s w) = true ↔ incident s x w := by
  unfold tips signed incident paley
  decide +kernel

theorem mark_bit : ∀ (x y w : Fin 7) (s : Bool),
    marks[paired x y]!.testBit (signed s w) = true ↔
      ∃ a : Fin 7, paley y a ∧ paley a x ∧ incident s a w := by
  unfold marks paired signed incident paley
  decide +kernel

theorem run_bit : ∀ (x y u v : Fin 7),
    runs[paired x y]!.testBit (paired u v) = true ↔
      ∃ a b : Fin 7, paley y a ∧ paley a b ∧ paley b x ∧ paley a u ∧ paley v b := by
  unfold runs paired paley
  decide +kernel

/-- After translating the first exterior colour to zero, its ordinary digit
only carries the sign and its paired digit only carries the second colour. -/
def atZero (pairedPort : Bool) (M : ℕ) : ℕ :=
  if pairedPort then M &&& 127 else (M &&& 1) ||| ((M >>> 6) &&& 2)

theorem signed_zero (M : ℕ) (s : Bool) :
    (atZero false M).testBit s.toNat = M.testBit (signed s 0) := by
  cases s with
  | false =>
    change (((M &&& 1) ||| ((M >>> 6) &&& 2)).testBit 0) = M.testBit 0
    simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight]
    change (M.testBit 0 && true || M.testBit 6 && false) = M.testBit 0
    simp
  | true =>
    change (((M &&& 1) ||| ((M >>> 6) &&& 2)).testBit 1) = M.testBit 7
    simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight]
    change (M.testBit 1 && false || M.testBit 7 && true) = M.testBit 7
    simp

theorem paired_zero (M : ℕ) (v : Fin 7) :
    (atZero true M).testBit v.val = M.testBit (paired 0 v) := by
  have ones : (127 : ℕ).testBit v.val = true := by revert v; decide +kernel
  simp [atZero, paired, Nat.testBit_and, ones]

end Seven.GateTable
