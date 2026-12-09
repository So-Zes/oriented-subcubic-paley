module

public import Draft.Parts.Contract

@[expose] public section

/-!
# The base case of Theorem 1

`Core 10` speaks only about order nine.  A cubic arc set has an even number of vertices
(the degree sum is twice the number of arcs), so there is nothing to check.
-/
namespace Seven.Base
open Seven

section Parity
variable {V : Type*} [DecidableEq V]

/-- every arc leaves exactly one vertex of the support -/
theorem sum_out (A : Finset (V × V)) :
    ∑ v ∈ supp A, (A.filter fun e => e.1 = v).card = A.card := by
  have h : ∀ e ∈ A, Prod.fst e ∈ supp A := by
    intro e he
    unfold supp
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
  exact (Finset.card_eq_sum_card_fiberwise h).symm

/-- every arc enters exactly one vertex of the support -/
theorem sum_in (A : Finset (V × V)) :
    ∑ v ∈ supp A, (A.filter fun e => e.2 = v).card = A.card := by
  have h : ∀ e ∈ A, Prod.snd e ∈ supp A := by
    intro e he
    unfold supp
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
  exact (Finset.card_eq_sum_card_fiberwise h).symm

/-- the degree sum is twice the number of arcs -/
theorem sum_deg (A : Finset (V × V)) : ∑ v ∈ supp A, deg A v = 2 * A.card := by
  unfold deg
  rw [Finset.sum_add_distrib, sum_out, sum_in]
  omega

/-- a cubic arc set has three times as many vertices as half its arcs -/
theorem three_mul_card {A : Finset (V × V)} (h : ∀ v ∈ supp A, deg A v = 3) :
    3 * (supp A).card = 2 * A.card := by
  have s := sum_deg A
  rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul] at s
  omega

end Parity

/-- the base case: no cyclically four-edge-connected cubic arc set has order nine -/
theorem coreBase : Stmt.CoreBase := by
  unfold Stmt.CoreBase Core
  intro A hA h8 h10
  have := three_mul_card hA.cubic
  omega

end Seven.Base
