module

public import Draft.Parts.Kernel.Slice

@[expose] public section

/-!
# The cube

Every orientation of the cube (edges as in the fourth sporadic list, bit `i` true means the listed direction)
has a map to the tournament, except 48 orientations.  Each of these is a copy of the listed orientation or of
its reverse under an automorphism of the cube (`copies`).  Bit slicing over all 2^12 orientations at once.
-/
namespace Seven.Tables.U_Cube
open Seven.Slice

/-- the edges -/
def E : List (Nat × Nat) := [(1, 0), (0, 2), (0, 4), (1, 3), (5, 1), (2, 3), (6, 2), (7, 3), (4, 5), (6, 4), (7, 5), (7, 6)]

/-- the orientations without map: bits, list (0 as listed, 1 reversed), automorphism -/
def bad : List (List Bool × Nat × List Nat) :=
  [([false, false, false, false, false, false, false, false, false, false, false, false], 0, [4, 5, 6, 7, 0, 1, 2, 3]),
   ([false, false, false, false, true, false, false, false, false, false, true, false], 0, [4, 5, 0, 1, 6, 7, 2, 3]),
   ([false, false, false, false, true, false, false, true, false, false, false, false], 0, [2, 3, 0, 1, 6, 7, 4, 5]),
   ([false, false, false, true, false, false, true, false, true, false, true, false], 0, [3, 1, 7, 5, 2, 0, 6, 4]),
   ([false, false, false, true, false, true, false, true, false, true, false, false], 0, [5, 1, 7, 3, 4, 0, 6, 2]),
   ([false, false, false, true, true, false, false, false, false, false, false, false], 0, [2, 3, 6, 7, 0, 1, 4, 5]),
   ([false, false, true, false, true, false, true, false, true, false, true, true], 0, [4, 0, 5, 1, 6, 2, 7, 3]),
   ([false, false, true, true, false, false, true, true, false, true, true, false], 0, [1, 0, 5, 4, 3, 2, 7, 6]),
   ([false, false, true, true, true, false, false, true, false, false, true, true], 0, [0, 2, 4, 6, 1, 3, 5, 7]),
   ([false, false, true, true, true, true, false, false, false, false, true, true], 0, [5, 7, 4, 6, 1, 3, 0, 2]),
   ([false, false, true, true, true, true, false, true, false, false, true, false], 0, [5, 7, 1, 3, 4, 6, 0, 2]),
   ([false, false, true, true, true, true, true, true, false, false, true, true], 0, [0, 2, 1, 3, 4, 6, 5, 7]),
   ([false, true, false, false, false, false, false, true, false, false, true, true], 0, [0, 4, 2, 6, 1, 5, 3, 7]),
   ([false, true, false, false, false, false, false, true, true, false, false, true], 0, [3, 7, 2, 6, 1, 5, 0, 4]),
   ([false, true, false, false, false, false, false, true, true, false, true, false], 0, [3, 7, 1, 5, 2, 6, 0, 4]),
   ([false, true, false, false, false, false, false, true, true, true, true, true], 0, [0, 4, 1, 5, 2, 6, 3, 7]),
   ([false, true, false, false, true, true, false, true, false, true, false, true], 0, [2, 0, 3, 1, 6, 4, 7, 5]),
   ([false, true, false, true, false, false, true, true, false, true, true, false], 0, [1, 0, 3, 2, 5, 4, 7, 6]),
   ([false, true, true, false, false, true, false, true, false, true, false, true], 0, [7, 5, 6, 4, 3, 1, 2, 0]),
   ([false, true, true, false, true, true, false, true, true, true, false, true], 0, [7, 5, 3, 1, 6, 4, 2, 0]),
   ([false, true, true, false, true, true, true, false, true, false, true, true], 0, [7, 3, 5, 1, 6, 2, 4, 0]),
   ([false, true, true, true, false, false, false, true, false, true, true, false], 0, [7, 6, 5, 4, 3, 2, 1, 0]),
   ([false, true, true, true, false, false, true, true, false, false, true, false], 0, [7, 6, 3, 2, 5, 4, 1, 0]),
   ([false, true, true, true, true, false, true, false, true, false, true, true], 0, [7, 3, 6, 2, 5, 1, 4, 0]),
   ([true, false, false, false, false, true, false, true, false, true, false, false], 0, [5, 1, 4, 0, 7, 3, 6, 2]),
   ([true, false, false, false, true, true, false, false, true, true, false, true], 0, [5, 4, 1, 0, 7, 6, 3, 2]),
   ([true, false, false, false, true, true, true, false, true, false, false, true], 0, [3, 2, 1, 0, 7, 6, 5, 4]),
   ([true, false, false, true, false, false, false, true, false, true, false, false], 0, [6, 2, 4, 0, 7, 3, 5, 1]),
   ([true, false, false, true, false, false, true, false, false, false, true, false], 0, [6, 4, 2, 0, 7, 5, 3, 1]),
   ([true, false, false, true, true, false, true, false, true, false, true, false], 0, [3, 1, 2, 0, 7, 5, 6, 4]),
   ([true, false, true, false, true, true, false, false, true, false, false, true], 0, [5, 4, 7, 6, 1, 0, 3, 2]),
   ([true, false, true, true, false, false, true, false, true, false, true, false], 0, [6, 4, 7, 5, 2, 0, 3, 1]),
   ([true, false, true, true, true, true, true, false, false, false, false, false], 0, [2, 6, 3, 7, 0, 4, 1, 5]),
   ([true, false, true, true, true, true, true, false, false, true, false, true], 0, [2, 6, 0, 4, 3, 7, 1, 5]),
   ([true, false, true, true, true, true, true, false, false, true, true, false], 0, [1, 5, 0, 4, 3, 7, 2, 6]),
   ([true, false, true, true, true, true, true, false, true, true, false, false], 0, [1, 5, 3, 7, 0, 4, 2, 6]),
   ([true, true, false, false, false, false, false, false, true, true, false, false], 0, [4, 6, 5, 7, 0, 2, 1, 3]),
   ([true, true, false, false, false, false, true, false, true, true, false, true], 0, [4, 6, 0, 2, 5, 7, 1, 3]),
   ([true, true, false, false, false, false, true, true, true, true, false, false], 0, [1, 3, 0, 2, 5, 7, 4, 6]),
   ([true, true, false, false, false, true, true, false, true, true, false, false], 0, [1, 3, 5, 7, 0, 2, 4, 6]),
   ([true, true, false, false, true, true, false, false, true, false, false, true], 0, [3, 2, 7, 6, 1, 0, 5, 4]),
   ([true, true, false, true, false, true, false, true, false, true, false, false], 0, [6, 2, 7, 3, 4, 0, 5, 1]),
   ([true, true, true, false, false, true, true, true, true, true, true, true], 0, [0, 1, 4, 5, 2, 3, 6, 7]),
   ([true, true, true, false, true, false, true, false, true, false, true, true], 0, [4, 0, 6, 2, 5, 1, 7, 3]),
   ([true, true, true, false, true, true, false, true, false, true, false, true], 0, [2, 0, 6, 4, 3, 1, 7, 5]),
   ([true, true, true, true, false, true, true, false, true, true, true, true], 0, [6, 7, 4, 5, 2, 3, 0, 1]),
   ([true, true, true, true, false, true, true, true, true, true, false, true], 0, [6, 7, 2, 3, 4, 5, 0, 1]),
   ([true, true, true, true, true, true, true, true, true, true, true, true], 0, [0, 1, 2, 3, 4, 5, 6, 7])]

/-- the bits of the orientation number `k` without map -/
def bits (k : Nat) : List Bool := (bad.getD k ([], 0, [])).1

/-- the digits `j, j + 1, …` of the orientation are the bits of `l` -/
def Pin (o : Nat → Bool) : List Bool → Nat → Prop
  | [], _ => Nat.testBit 3 (o 0).toNat = true
  | c :: l, j => Nat.testBit (if c then 2 else 1) (o j).toNat = true ∧ Pin o l (j + 1)

theorem pin_get {o : Nat → Bool} : ∀ {l : List Bool} {j : Nat}, Pin o l j → ∀ i, i < l.length →
    o (j + i) = l.getD i false
  | [], _, _, i, h => absurd h (Nat.not_lt_zero i)
  | c :: _, j, ⟨b, _⟩, 0, _ => by
    show o j = c
    revert b
    cases c <;> cases o j <;> decide
  | _ :: _, j, ⟨_, p⟩, i + 1, h => by
    rw [show j + (i + 1) = j + 1 + i by omega]
    exact pin_get p i (Nat.lt_of_succ_lt_succ h)

/-- the check, over an abstract algebra -/
def prog {α : Type} (A : Alg α) : α :=
  (A.or (A.ex fun v1 => (A.when (mem 66 v1) (A.and (edge A v1 0 0) (A.ex fun v2 => (A.and (edge A 0 v2 1) (A.ex fun v7 => (A.and (A.ex fun v3 => (A.and (edge A v1 v3 3) (A.and (edge A v2 v3 5) (edge A v7 v3 7)))) (A.ex fun v4 => (A.and (edge A 0 v4 2) (A.and (A.ex fun v5 => (A.and (edge A v5 v1 4) (A.and (edge A v4 v5 8) (edge A v7 v5 10)))) (A.ex fun v6 => (A.and (edge A v6 v2 6) (A.and (edge A v6 v4 9) (edge A v7 v6 11))))))))))))))
    (A.or (A.and (A.dig 0 1) (A.and (A.dig 1 1) (A.and (A.dig 2 1) (A.and (A.dig 3 1) (A.and (A.dig 4 1) (A.and (A.dig 5 1) (A.and (A.dig 6 1) (A.and (A.dig 7 1) (A.and (A.dig 8 1) (A.and (A.dig 9 1) (A.and (A.dig 10 1) (A.and (A.dig 11 1) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 1) (A.and (A.dig 1 1) (A.and (A.dig 2 1) (A.and (A.dig 3 1) (A.and (A.dig 4 2) (A.and (A.dig 5 1) (A.and (A.dig 6 1) (A.and (A.dig 7 1) (A.and (A.dig 8 1) (A.and (A.dig 9 1) (A.and (A.dig 10 2) (A.and (A.dig 11 1) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 1) (A.and (A.dig 1 1) (A.and (A.dig 2 1) (A.and (A.dig 3 1) (A.and (A.dig 4 2) (A.and (A.dig 5 1) (A.and (A.dig 6 1) (A.and (A.dig 7 2) (A.and (A.dig 8 1) (A.and (A.dig 9 1) (A.and (A.dig 10 1) (A.and (A.dig 11 1) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 1) (A.and (A.dig 1 1) (A.and (A.dig 2 1) (A.and (A.dig 3 2) (A.and (A.dig 4 1) (A.and (A.dig 5 1) (A.and (A.dig 6 2) (A.and (A.dig 7 1) (A.and (A.dig 8 2) (A.and (A.dig 9 1) (A.and (A.dig 10 2) (A.and (A.dig 11 1) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 1) (A.and (A.dig 1 1) (A.and (A.dig 2 1) (A.and (A.dig 3 2) (A.and (A.dig 4 1) (A.and (A.dig 5 2) (A.and (A.dig 6 1) (A.and (A.dig 7 2) (A.and (A.dig 8 1) (A.and (A.dig 9 2) (A.and (A.dig 10 1) (A.and (A.dig 11 1) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 1) (A.and (A.dig 1 1) (A.and (A.dig 2 1) (A.and (A.dig 3 2) (A.and (A.dig 4 2) (A.and (A.dig 5 1) (A.and (A.dig 6 1) (A.and (A.dig 7 1) (A.and (A.dig 8 1) (A.and (A.dig 9 1) (A.and (A.dig 10 1) (A.and (A.dig 11 1) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 1) (A.and (A.dig 1 1) (A.and (A.dig 2 2) (A.and (A.dig 3 1) (A.and (A.dig 4 2) (A.and (A.dig 5 1) (A.and (A.dig 6 2) (A.and (A.dig 7 1) (A.and (A.dig 8 2) (A.and (A.dig 9 1) (A.and (A.dig 10 2) (A.and (A.dig 11 2) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 1) (A.and (A.dig 1 1) (A.and (A.dig 2 2) (A.and (A.dig 3 2) (A.and (A.dig 4 1) (A.and (A.dig 5 1) (A.and (A.dig 6 2) (A.and (A.dig 7 2) (A.and (A.dig 8 1) (A.and (A.dig 9 2) (A.and (A.dig 10 2) (A.and (A.dig 11 1) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 1) (A.and (A.dig 1 1) (A.and (A.dig 2 2) (A.and (A.dig 3 2) (A.and (A.dig 4 2) (A.and (A.dig 5 1) (A.and (A.dig 6 1) (A.and (A.dig 7 2) (A.and (A.dig 8 1) (A.and (A.dig 9 1) (A.and (A.dig 10 2) (A.and (A.dig 11 2) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 1) (A.and (A.dig 1 1) (A.and (A.dig 2 2) (A.and (A.dig 3 2) (A.and (A.dig 4 2) (A.and (A.dig 5 2) (A.and (A.dig 6 1) (A.and (A.dig 7 1) (A.and (A.dig 8 1) (A.and (A.dig 9 1) (A.and (A.dig 10 2) (A.and (A.dig 11 2) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 1) (A.and (A.dig 1 1) (A.and (A.dig 2 2) (A.and (A.dig 3 2) (A.and (A.dig 4 2) (A.and (A.dig 5 2) (A.and (A.dig 6 1) (A.and (A.dig 7 2) (A.and (A.dig 8 1) (A.and (A.dig 9 1) (A.and (A.dig 10 2) (A.and (A.dig 11 1) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 1) (A.and (A.dig 1 1) (A.and (A.dig 2 2) (A.and (A.dig 3 2) (A.and (A.dig 4 2) (A.and (A.dig 5 2) (A.and (A.dig 6 2) (A.and (A.dig 7 2) (A.and (A.dig 8 1) (A.and (A.dig 9 1) (A.and (A.dig 10 2) (A.and (A.dig 11 2) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 1) (A.and (A.dig 1 2) (A.and (A.dig 2 1) (A.and (A.dig 3 1) (A.and (A.dig 4 1) (A.and (A.dig 5 1) (A.and (A.dig 6 1) (A.and (A.dig 7 2) (A.and (A.dig 8 1) (A.and (A.dig 9 1) (A.and (A.dig 10 2) (A.and (A.dig 11 2) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 1) (A.and (A.dig 1 2) (A.and (A.dig 2 1) (A.and (A.dig 3 1) (A.and (A.dig 4 1) (A.and (A.dig 5 1) (A.and (A.dig 6 1) (A.and (A.dig 7 2) (A.and (A.dig 8 2) (A.and (A.dig 9 1) (A.and (A.dig 10 1) (A.and (A.dig 11 2) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 1) (A.and (A.dig 1 2) (A.and (A.dig 2 1) (A.and (A.dig 3 1) (A.and (A.dig 4 1) (A.and (A.dig 5 1) (A.and (A.dig 6 1) (A.and (A.dig 7 2) (A.and (A.dig 8 2) (A.and (A.dig 9 1) (A.and (A.dig 10 2) (A.and (A.dig 11 1) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 1) (A.and (A.dig 1 2) (A.and (A.dig 2 1) (A.and (A.dig 3 1) (A.and (A.dig 4 1) (A.and (A.dig 5 1) (A.and (A.dig 6 1) (A.and (A.dig 7 2) (A.and (A.dig 8 2) (A.and (A.dig 9 2) (A.and (A.dig 10 2) (A.and (A.dig 11 2) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 1) (A.and (A.dig 1 2) (A.and (A.dig 2 1) (A.and (A.dig 3 1) (A.and (A.dig 4 2) (A.and (A.dig 5 2) (A.and (A.dig 6 1) (A.and (A.dig 7 2) (A.and (A.dig 8 1) (A.and (A.dig 9 2) (A.and (A.dig 10 1) (A.and (A.dig 11 2) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 1) (A.and (A.dig 1 2) (A.and (A.dig 2 1) (A.and (A.dig 3 2) (A.and (A.dig 4 1) (A.and (A.dig 5 1) (A.and (A.dig 6 2) (A.and (A.dig 7 2) (A.and (A.dig 8 1) (A.and (A.dig 9 2) (A.and (A.dig 10 2) (A.and (A.dig 11 1) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 1) (A.and (A.dig 1 2) (A.and (A.dig 2 2) (A.and (A.dig 3 1) (A.and (A.dig 4 1) (A.and (A.dig 5 2) (A.and (A.dig 6 1) (A.and (A.dig 7 2) (A.and (A.dig 8 1) (A.and (A.dig 9 2) (A.and (A.dig 10 1) (A.and (A.dig 11 2) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 1) (A.and (A.dig 1 2) (A.and (A.dig 2 2) (A.and (A.dig 3 1) (A.and (A.dig 4 2) (A.and (A.dig 5 2) (A.and (A.dig 6 1) (A.and (A.dig 7 2) (A.and (A.dig 8 2) (A.and (A.dig 9 2) (A.and (A.dig 10 1) (A.and (A.dig 11 2) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 1) (A.and (A.dig 1 2) (A.and (A.dig 2 2) (A.and (A.dig 3 1) (A.and (A.dig 4 2) (A.and (A.dig 5 2) (A.and (A.dig 6 2) (A.and (A.dig 7 1) (A.and (A.dig 8 2) (A.and (A.dig 9 1) (A.and (A.dig 10 2) (A.and (A.dig 11 2) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 1) (A.and (A.dig 1 2) (A.and (A.dig 2 2) (A.and (A.dig 3 2) (A.and (A.dig 4 1) (A.and (A.dig 5 1) (A.and (A.dig 6 1) (A.and (A.dig 7 2) (A.and (A.dig 8 1) (A.and (A.dig 9 2) (A.and (A.dig 10 2) (A.and (A.dig 11 1) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 1) (A.and (A.dig 1 2) (A.and (A.dig 2 2) (A.and (A.dig 3 2) (A.and (A.dig 4 1) (A.and (A.dig 5 1) (A.and (A.dig 6 2) (A.and (A.dig 7 2) (A.and (A.dig 8 1) (A.and (A.dig 9 1) (A.and (A.dig 10 2) (A.and (A.dig 11 1) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 1) (A.and (A.dig 1 2) (A.and (A.dig 2 2) (A.and (A.dig 3 2) (A.and (A.dig 4 2) (A.and (A.dig 5 1) (A.and (A.dig 6 2) (A.and (A.dig 7 1) (A.and (A.dig 8 2) (A.and (A.dig 9 1) (A.and (A.dig 10 2) (A.and (A.dig 11 2) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 2) (A.and (A.dig 1 1) (A.and (A.dig 2 1) (A.and (A.dig 3 1) (A.and (A.dig 4 1) (A.and (A.dig 5 2) (A.and (A.dig 6 1) (A.and (A.dig 7 2) (A.and (A.dig 8 1) (A.and (A.dig 9 2) (A.and (A.dig 10 1) (A.and (A.dig 11 1) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 2) (A.and (A.dig 1 1) (A.and (A.dig 2 1) (A.and (A.dig 3 1) (A.and (A.dig 4 2) (A.and (A.dig 5 2) (A.and (A.dig 6 1) (A.and (A.dig 7 1) (A.and (A.dig 8 2) (A.and (A.dig 9 2) (A.and (A.dig 10 1) (A.and (A.dig 11 2) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 2) (A.and (A.dig 1 1) (A.and (A.dig 2 1) (A.and (A.dig 3 1) (A.and (A.dig 4 2) (A.and (A.dig 5 2) (A.and (A.dig 6 2) (A.and (A.dig 7 1) (A.and (A.dig 8 2) (A.and (A.dig 9 1) (A.and (A.dig 10 1) (A.and (A.dig 11 2) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 2) (A.and (A.dig 1 1) (A.and (A.dig 2 1) (A.and (A.dig 3 2) (A.and (A.dig 4 1) (A.and (A.dig 5 1) (A.and (A.dig 6 1) (A.and (A.dig 7 2) (A.and (A.dig 8 1) (A.and (A.dig 9 2) (A.and (A.dig 10 1) (A.and (A.dig 11 1) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 2) (A.and (A.dig 1 1) (A.and (A.dig 2 1) (A.and (A.dig 3 2) (A.and (A.dig 4 1) (A.and (A.dig 5 1) (A.and (A.dig 6 2) (A.and (A.dig 7 1) (A.and (A.dig 8 1) (A.and (A.dig 9 1) (A.and (A.dig 10 2) (A.and (A.dig 11 1) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 2) (A.and (A.dig 1 1) (A.and (A.dig 2 1) (A.and (A.dig 3 2) (A.and (A.dig 4 2) (A.and (A.dig 5 1) (A.and (A.dig 6 2) (A.and (A.dig 7 1) (A.and (A.dig 8 2) (A.and (A.dig 9 1) (A.and (A.dig 10 2) (A.and (A.dig 11 1) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 2) (A.and (A.dig 1 1) (A.and (A.dig 2 2) (A.and (A.dig 3 1) (A.and (A.dig 4 2) (A.and (A.dig 5 2) (A.and (A.dig 6 1) (A.and (A.dig 7 1) (A.and (A.dig 8 2) (A.and (A.dig 9 1) (A.and (A.dig 10 1) (A.and (A.dig 11 2) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 2) (A.and (A.dig 1 1) (A.and (A.dig 2 2) (A.and (A.dig 3 2) (A.and (A.dig 4 1) (A.and (A.dig 5 1) (A.and (A.dig 6 2) (A.and (A.dig 7 1) (A.and (A.dig 8 2) (A.and (A.dig 9 1) (A.and (A.dig 10 2) (A.and (A.dig 11 1) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 2) (A.and (A.dig 1 1) (A.and (A.dig 2 2) (A.and (A.dig 3 2) (A.and (A.dig 4 2) (A.and (A.dig 5 2) (A.and (A.dig 6 2) (A.and (A.dig 7 1) (A.and (A.dig 8 1) (A.and (A.dig 9 1) (A.and (A.dig 10 1) (A.and (A.dig 11 1) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 2) (A.and (A.dig 1 1) (A.and (A.dig 2 2) (A.and (A.dig 3 2) (A.and (A.dig 4 2) (A.and (A.dig 5 2) (A.and (A.dig 6 2) (A.and (A.dig 7 1) (A.and (A.dig 8 1) (A.and (A.dig 9 2) (A.and (A.dig 10 1) (A.and (A.dig 11 2) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 2) (A.and (A.dig 1 1) (A.and (A.dig 2 2) (A.and (A.dig 3 2) (A.and (A.dig 4 2) (A.and (A.dig 5 2) (A.and (A.dig 6 2) (A.and (A.dig 7 1) (A.and (A.dig 8 1) (A.and (A.dig 9 2) (A.and (A.dig 10 2) (A.and (A.dig 11 1) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 2) (A.and (A.dig 1 1) (A.and (A.dig 2 2) (A.and (A.dig 3 2) (A.and (A.dig 4 2) (A.and (A.dig 5 2) (A.and (A.dig 6 2) (A.and (A.dig 7 1) (A.and (A.dig 8 2) (A.and (A.dig 9 2) (A.and (A.dig 10 1) (A.and (A.dig 11 1) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 2) (A.and (A.dig 1 2) (A.and (A.dig 2 1) (A.and (A.dig 3 1) (A.and (A.dig 4 1) (A.and (A.dig 5 1) (A.and (A.dig 6 1) (A.and (A.dig 7 1) (A.and (A.dig 8 2) (A.and (A.dig 9 2) (A.and (A.dig 10 1) (A.and (A.dig 11 1) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 2) (A.and (A.dig 1 2) (A.and (A.dig 2 1) (A.and (A.dig 3 1) (A.and (A.dig 4 1) (A.and (A.dig 5 1) (A.and (A.dig 6 2) (A.and (A.dig 7 1) (A.and (A.dig 8 2) (A.and (A.dig 9 2) (A.and (A.dig 10 1) (A.and (A.dig 11 2) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 2) (A.and (A.dig 1 2) (A.and (A.dig 2 1) (A.and (A.dig 3 1) (A.and (A.dig 4 1) (A.and (A.dig 5 1) (A.and (A.dig 6 2) (A.and (A.dig 7 2) (A.and (A.dig 8 2) (A.and (A.dig 9 2) (A.and (A.dig 10 1) (A.and (A.dig 11 1) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 2) (A.and (A.dig 1 2) (A.and (A.dig 2 1) (A.and (A.dig 3 1) (A.and (A.dig 4 1) (A.and (A.dig 5 2) (A.and (A.dig 6 2) (A.and (A.dig 7 1) (A.and (A.dig 8 2) (A.and (A.dig 9 2) (A.and (A.dig 10 1) (A.and (A.dig 11 1) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 2) (A.and (A.dig 1 2) (A.and (A.dig 2 1) (A.and (A.dig 3 1) (A.and (A.dig 4 2) (A.and (A.dig 5 2) (A.and (A.dig 6 1) (A.and (A.dig 7 1) (A.and (A.dig 8 2) (A.and (A.dig 9 1) (A.and (A.dig 10 1) (A.and (A.dig 11 2) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 2) (A.and (A.dig 1 2) (A.and (A.dig 2 1) (A.and (A.dig 3 2) (A.and (A.dig 4 1) (A.and (A.dig 5 2) (A.and (A.dig 6 1) (A.and (A.dig 7 2) (A.and (A.dig 8 1) (A.and (A.dig 9 2) (A.and (A.dig 10 1) (A.and (A.dig 11 1) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 2) (A.and (A.dig 1 2) (A.and (A.dig 2 2) (A.and (A.dig 3 1) (A.and (A.dig 4 1) (A.and (A.dig 5 2) (A.and (A.dig 6 2) (A.and (A.dig 7 2) (A.and (A.dig 8 2) (A.and (A.dig 9 2) (A.and (A.dig 10 2) (A.and (A.dig 11 2) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 2) (A.and (A.dig 1 2) (A.and (A.dig 2 2) (A.and (A.dig 3 1) (A.and (A.dig 4 2) (A.and (A.dig 5 1) (A.and (A.dig 6 2) (A.and (A.dig 7 1) (A.and (A.dig 8 2) (A.and (A.dig 9 1) (A.and (A.dig 10 2) (A.and (A.dig 11 2) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 2) (A.and (A.dig 1 2) (A.and (A.dig 2 2) (A.and (A.dig 3 1) (A.and (A.dig 4 2) (A.and (A.dig 5 2) (A.and (A.dig 6 1) (A.and (A.dig 7 2) (A.and (A.dig 8 1) (A.and (A.dig 9 2) (A.and (A.dig 10 1) (A.and (A.dig 11 2) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 2) (A.and (A.dig 1 2) (A.and (A.dig 2 2) (A.and (A.dig 3 2) (A.and (A.dig 4 1) (A.and (A.dig 5 2) (A.and (A.dig 6 2) (A.and (A.dig 7 1) (A.and (A.dig 8 2) (A.and (A.dig 9 2) (A.and (A.dig 10 2) (A.and (A.dig 11 2) (A.dig 0 3)))))))))))))
    (A.or (A.and (A.dig 0 2) (A.and (A.dig 1 2) (A.and (A.dig 2 2) (A.and (A.dig 3 2) (A.and (A.dig 4 1) (A.and (A.dig 5 2) (A.and (A.dig 6 2) (A.and (A.dig 7 2) (A.and (A.dig 8 2) (A.and (A.dig 9 2) (A.and (A.dig 10 1) (A.and (A.dig 11 2) (A.dig 0 3)))))))))))))
    (A.and (A.dig 0 2) (A.and (A.dig 1 2) (A.and (A.dig 2 2) (A.and (A.dig 3 2) (A.and (A.dig 4 2) (A.and (A.dig 5 2) (A.and (A.dig 6 2) (A.and (A.dig 7 2) (A.and (A.dig 8 2) (A.and (A.dig 9 2) (A.and (A.dig 10 2) (A.and (A.dig 11 2) (A.dig 0 3)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem ok : Nat.beq (prog (num (List.replicate 12 2))) (ones (List.replicate 12 2)) = true := by decide +kernel

theorem table (o : Nat → Bool) : (∃ f : Nat → Nat, (∀ v, f v < 7) ∧ Resp E o f) ∨ ∃ k, k < 48 ∧ Pin o (bits k) 0 := by
  have h := use ok (ok_two o 12) (P := prog (sem fun j => (o j).toNat)) (by unfold prog; slice_rel (ok_two o 12))
  rcases h with h | h
  · obtain ⟨v1, h1, _, e0, ⟨v2, h2, e1, ⟨v7, h7, ⟨v3, h3, e3, e5, e7⟩, ⟨v4, h4, e2, ⟨v5, h5, e4, e8, e10⟩, ⟨v6, h6, e6, e9, e11⟩⟩⟩⟩⟩ := h
    exact Or.inl ⟨fun v => [0, v1, v2, v3, v4, v5, v6, v7].getD v 0, getD_bound (by simp [h1, h2, h3, h4, h5, h6, h7]), edge_fit e0, edge_fit e1, edge_fit e2, edge_fit e3, edge_fit e4, edge_fit e5, edge_fit e6, edge_fit e7, edge_fit e8, edge_fit e9, edge_fit e10, edge_fit e11, trivial⟩
  · rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact Or.inr ⟨0, by decide, h⟩
    · exact Or.inr ⟨1, by decide, h⟩
    · exact Or.inr ⟨2, by decide, h⟩
    · exact Or.inr ⟨3, by decide, h⟩
    · exact Or.inr ⟨4, by decide, h⟩
    · exact Or.inr ⟨5, by decide, h⟩
    · exact Or.inr ⟨6, by decide, h⟩
    · exact Or.inr ⟨7, by decide, h⟩
    · exact Or.inr ⟨8, by decide, h⟩
    · exact Or.inr ⟨9, by decide, h⟩
    · exact Or.inr ⟨10, by decide, h⟩
    · exact Or.inr ⟨11, by decide, h⟩
    · exact Or.inr ⟨12, by decide, h⟩
    · exact Or.inr ⟨13, by decide, h⟩
    · exact Or.inr ⟨14, by decide, h⟩
    · exact Or.inr ⟨15, by decide, h⟩
    · exact Or.inr ⟨16, by decide, h⟩
    · exact Or.inr ⟨17, by decide, h⟩
    · exact Or.inr ⟨18, by decide, h⟩
    · exact Or.inr ⟨19, by decide, h⟩
    · exact Or.inr ⟨20, by decide, h⟩
    · exact Or.inr ⟨21, by decide, h⟩
    · exact Or.inr ⟨22, by decide, h⟩
    · exact Or.inr ⟨23, by decide, h⟩
    · exact Or.inr ⟨24, by decide, h⟩
    · exact Or.inr ⟨25, by decide, h⟩
    · exact Or.inr ⟨26, by decide, h⟩
    · exact Or.inr ⟨27, by decide, h⟩
    · exact Or.inr ⟨28, by decide, h⟩
    · exact Or.inr ⟨29, by decide, h⟩
    · exact Or.inr ⟨30, by decide, h⟩
    · exact Or.inr ⟨31, by decide, h⟩
    · exact Or.inr ⟨32, by decide, h⟩
    · exact Or.inr ⟨33, by decide, h⟩
    · exact Or.inr ⟨34, by decide, h⟩
    · exact Or.inr ⟨35, by decide, h⟩
    · exact Or.inr ⟨36, by decide, h⟩
    · exact Or.inr ⟨37, by decide, h⟩
    · exact Or.inr ⟨38, by decide, h⟩
    · exact Or.inr ⟨39, by decide, h⟩
    · exact Or.inr ⟨40, by decide, h⟩
    · exact Or.inr ⟨41, by decide, h⟩
    · exact Or.inr ⟨42, by decide, h⟩
    · exact Or.inr ⟨43, by decide, h⟩
    · exact Or.inr ⟨44, by decide, h⟩
    · exact Or.inr ⟨45, by decide, h⟩
    · exact Or.inr ⟨46, by decide, h⟩
    · exact Or.inr ⟨47, by decide, h⟩

end Seven.Tables.U_Cube
