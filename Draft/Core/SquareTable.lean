module

public import Draft.Core.SquareStrategies

@[expose] public section

/-!
# Strategies for all 256 orientations of the square and its four spokes

The table is indexed by the four rim bits followed by the four spoke bits,
least significant first. Every row is checked against the bit masks of all
343 normalized boundary colourings.
-/

namespace Seven.SquareMasks

def strategies : Array Strategy := #[
  .twoArcs 0 1 2 3, .arc 0 1, .arc 1 2, .tree 0 1 2 3 2,
  .arc 2 3, .full, .tree 0 1 2 3 1, .arc 0 3,
  .arc 3 0, .tree 0 1 2 3 0, .full, .arc 3 2,
  .tree 0 1 2 3 0, .arc 2 1, .arc 1 0, .twoArcs 0 1 2 3,
  .tree 0 1 2 3 0, .tree 0 2 1 3 4, .arc 3 2, .full,
  .twoArcs 0 1 2 3, .unequal 0 2, .twoUnequal 0 2 1 3, .tree 0 2 1 3 8,
  .tree 0 1 2 3 8, .twoUnequal 0 2 1 3, .tree 0 2 1 3 1, .arc 1 2,
  .tree 0 1 2 3 7, .twoArcs 1 0 2 3, .tree 0 3 1 2 4, .tree 0 1 2 3 5,
  .tree 0 1 2 3 10, .tree 0 3 1 2 17, .tree 0 2 1 3 18, .twoUnequal 0 2 1 3,
  .arc 0 3, .tree 0 2 1 3 0, .full, .arc 2 3,
  .twoArcs 0 1 3 2, .tree 0 1 2 3 11, .unequal 1 3, .twoArcs 1 0 3 2,
  .twoUnequal 0 2 1 3, .tree 0 1 2 3 4, .tree 0 2 1 3 17, .tree 0 1 2 3 0,
  .tree 0 1 2 3 10, .arc 3 0, .arc 1 0, .unequal 0 1,
  .arc 3 0, .tree 0 2 1 3 1, .unequal 0 1, .arc 0 1,
  .tree 0 1 2 3 10, .tree 0 1 2 3 12, .tree 0 2 1 3 1, .arc 2 1,
  .tree 0 1 2 3 12, .tree 0 1 2 3 5, .arc 2 1, .tree 0 1 2 3 5,
  .tree 0 1 2 3 16, .twoArcs 0 1 2 3, .tree 0 1 2 3 18, .tree 0 1 2 3 29,
  .tree 0 2 1 3 8, .unequal 0 2, .twoUnequal 0 2 1 3, .twoArcs 0 1 3 2,
  .arc 1 0, .twoUnequal 0 2 1 3, .tree 0 2 1 3 2, .tree 0 3 1 2 18,
  .full, .tree 0 2 1 3 4, .arc 3 0, .tree 0 1 2 3 1,
  .tree 0 1 2 3 12, .tree 0 2 1 3 6, .tree 0 1 2 3 19, .tree 0 1 2 3 7,
  .tree 0 2 1 3 9, .full, .tree 0 1 2 3 1, .tree 0 2 1 3 10,
  .tree 0 1 2 3 12, .tree 0 1 2 3 20, .tree 0 2 1 3 3, .tree 0 3 1 2 19,
  .tree 0 1 2 3 29, .tree 0 2 1 3 5, .tree 0 3 1 2 12, .tree 0 1 2 3 5,
  .tree 0 2 1 3 22, .tree 0 3 1 2 25, .arc 0 1, .tree 0 1 2 3 12,
  .arc 0 3, .tree 0 2 1 3 2, .unequal 0 1, .arc 3 2,
  .arc 0 1, .tree 0 1 2 3 0, .tree 0 2 1 3 2, .tree 0 3 1 2 22,
  .unequal 0 1, .arc 3 2, .arc 1 2, .tree 0 2 1 3 6,
  .tree 0 1 2 3 14, .twoArcs 0 1 2 3, .arc 1 0, .twoUnequal 0 2 1 3,
  .tree 0 2 1 3 13, .unequal 1 3, .full, .tree 0 2 1 3 14,
  .tree 0 1 2 3 14, .tree 0 1 2 3 1, .tree 0 2 1 3 3, .tree 0 3 1 2 23,
  .twoUnequal 0 2 1 3, .twoArcs 0 1 3 2, .arc 1 2, .tree 0 1 2 3 1,
  .tree 0 1 2 3 2, .arc 2 1, .twoArcs 1 0 2 3, .twoUnequal 0 2 1 3,
  .tree 0 3 1 2 8, .tree 0 2 1 3 0, .tree 0 1 2 3 30, .tree 0 1 2 3 17,
  .tree 0 2 1 3 17, .full, .unequal 1 3, .tree 0 2 1 3 18,
  .twoUnequal 0 2 1 3, .arc 0 1, .twoArcs 1 0 3 2, .tree 0 1 2 3 16,
  .tree 0 2 1 3 25, .arc 0 3, .arc 2 3, .unequal 0 1,
  .tree 0 3 1 2 9, .tree 0 2 1 3 1, .tree 0 1 2 3 12, .arc 1 0,
  .arc 2 3, .unequal 0 1, .tree 0 2 1 3 1, .arc 1 2,
  .tree 0 1 2 3 0, .arc 1 0, .tree 0 3 1 2 6, .tree 0 2 1 3 9,
  .tree 0 1 2 3 10, .tree 0 3 1 2 19, .tree 0 2 1 3 26, .tree 0 1 2 3 2,
  .tree 0 3 1 2 12, .tree 0 2 1 3 0, .tree 0 1 2 3 11, .tree 0 1 2 3 19,
  .tree 0 2 1 3 21, .tree 0 1 2 3 30, .full, .tree 0 2 1 3 22,
  .tree 0 1 2 3 24, .tree 0 1 2 3 12, .tree 0 2 1 3 25, .tree 0 1 2 3 12,
  .tree 0 1 2 3 2, .arc 0 3, .tree 0 2 1 3 27, .full,
  .tree 0 3 1 2 13, .tree 0 2 1 3 1, .twoUnequal 0 2 1 3, .arc 0 1,
  .twoArcs 1 0 2 3, .twoUnequal 0 2 1 3, .unequal 0 2, .tree 0 2 1 3 23,
  .tree 0 1 2 3 2, .tree 0 1 2 3 13, .twoArcs 1 0 3 2, .tree 0 1 2 3 13,
  .tree 0 1 2 3 26, .arc 1 2, .tree 0 1 2 3 26, .tree 0 1 2 3 19,
  .arc 1 2, .tree 0 2 1 3 2, .tree 0 1 2 3 19, .tree 0 1 2 3 21,
  .arc 1 0, .unequal 0 1, .tree 0 2 1 3 2, .arc 0 3,
  .unequal 0 1, .arc 0 1, .arc 0 3, .tree 0 1 2 3 21,
  .tree 0 1 2 3 27, .tree 0 2 1 3 14, .tree 0 1 2 3 27, .twoUnequal 0 2 1 3,
  .twoArcs 0 1 2 3, .unequal 1 3, .tree 0 1 2 3 20, .twoArcs 1 0 2 3,
  .arc 3 2, .full, .tree 0 2 1 3 3, .arc 3 0,
  .twoUnequal 0 2 1 3, .tree 0 2 1 3 13, .tree 0 3 1 2 14, .tree 0 1 2 3 6,
  .tree 0 1 2 3 9, .tree 0 3 1 2 27, .twoArcs 0 1 3 2, .tree 0 1 2 3 24,
  .arc 2 1, .tree 0 2 1 3 2, .twoUnequal 0 2 1 3, .tree 0 1 2 3 23,
  .tree 0 2 1 3 23, .twoUnequal 0 2 1 3, .unequal 0 2, .twoArcs 1 0 3 2,
  .full, .arc 2 3, .tree 0 2 1 3 27, .tree 0 1 2 3 23,
  .twoArcs 0 1 2 3, .arc 0 1, .arc 1 2, .tree 0 1 2 3 2,
  .arc 2 3, .full, .tree 0 1 2 3 1, .arc 0 3,
  .arc 3 0, .tree 0 1 2 3 0, .full, .arc 3 2,
  .tree 0 1 2 3 0, .arc 2 1, .arc 1 0, .twoArcs 0 1 2 3]

def strategy (o : Fin 256) : Strategy := strategies[o.val]?.getD .full

private def row (o : Fin 256) : Bool :=
  decide (strategy o).Legal && Nat.beq ((strategy o).mask &&& squareMask o.val) (strategy o).mask

set_option maxRecDepth 16000
set_option maxHeartbeats 0 in
private theorem checked : ∀ o : Fin 256, row o = true := by decide +kernel

private theorem row_facts (r : Strategy) (o : ℕ)
    (ok : (decide r.Legal && Nat.beq (r.mask &&& squareMask o) r.mask) = true) :
    r.Legal ∧ r.mask &&& squareMask o = r.mask :=
  ⟨of_decide_eq_true (Bool.and_eq_true_iff.1 ok).1,
    Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.1 ok).2⟩

theorem strategy_legal (o : Fin 256) : (strategy o).Legal :=
  (row_facts (strategy o) o.val (checked o)).1

theorem strategy_extends (o : Fin 256) {b : Labels} (good : (strategy o).Realizes b) :
    ∃ a, Fits o.val a b :=
  (strategy o).extends_of_check (row_facts (strategy o) o.val (checked o)).2 good

private theorem nibble (signs : Fin 4 → Bool) :
    ∃ n : Fin 16, ∀ i : Fin 4, n.val.testBit i.val = signs i := by
  have exists4 : ∀ a b c d : Bool, ∃ n : Fin 16,
      n.val.testBit 0 = a ∧ n.val.testBit 1 = b ∧ n.val.testBit 2 = c ∧ n.val.testBit 3 = d := by
    decide +kernel
  obtain ⟨n,a,b,c,d⟩ := exists4 (signs 0) (signs 1) (signs 2) (signs 3)
  refine ⟨n,fun i => ?_⟩
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d

theorem encode (cycle spokes : Fin 4 → Bool) :
    ∃ o : Fin 256, (∀ i : Fin 4, o.val.testBit i.val = cycle i) ∧
      ∀ i : Fin 4, o.val.testBit (4+i.val) = spokes i := by
  obtain ⟨c,hc⟩ := nibble cycle
  obtain ⟨s,hs⟩ := nibble spokes
  have packed : ∀ c s : Fin 16, ∀ i : Fin 4,
      (c.val + 16*s.val).testBit i.val = c.val.testBit i.val ∧
      (c.val + 16*s.val).testBit (4+i.val) = s.val.testBit i.val := by decide +kernel
  refine ⟨⟨c.val + 16*s.val, by have := c.isLt; have := s.isLt; omega⟩,
    fun i => ((packed c s i).1).trans (hc i), fun i => ((packed c s i).2).trans (hs i)⟩

end Seven.SquareMasks
