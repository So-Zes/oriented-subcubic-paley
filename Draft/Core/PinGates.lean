module

public import Draft.Core.ClusterBudget

@[expose] public section

/-!
# The three reduction cases of Proposition 13.6

The numeric parameter counts physical runs. The finset of run arcs can be
smaller if two constructions have the same ordered pair of endpoints.

In the fork case, a four-element effective set can lie in the forbidden set
only when both physical runs are present in its cluster. This is the placement
addressed by G4.
-/

namespace Seven.Transversal

open Finset

variable {ι α : Type*} [DecidableEq α]

/-- Bounds on the unusable elements in each of the reductions of section 11.
The additional hypotheses in the fork case are exactly gates G2, G3 and G4.
Here `C i` contains every element of cluster i, and `E i` contains its effective elements. -/
inductive PinReduction (C E : ι → Finset α) (N runs : Finset α) (R : ℕ) : Prop
  | truncation (fewRuns : R ≤ 3) (slots : N.card ≤ 4)
      (twoRuns : 2 ≤ R → N.card ≤ 3)
  | fullPath (slots : N.card + R ≤ 4)
  | fork (slots : N.card + R ≤ 6)
      (g2 : R = 0 → ∀ i, ¬ E i ⊆ N)
      (g3 : R = 1 → N.card = 5 → ∀ i, E i ≠ N)
      (g4 : R = 2 → N.card = 4 → ∀ i, runs ⊆ C i → E i ≠ N)

/-- Each reduction leaves at least one usable element in every cluster.
Its forbidden elements and four-element clusters respect the global budget. -/
theorem PinReduction.usable_budget {C E : ι → Finset α} {N runs : Finset α} {R : ℕ}
    (red : PinReduction C E N runs R) (nr : runs.card ≤ R)
    (four : ∀ i, 4 ≤ (E i).card)
    (two : ∀ i, (E i).card = 4 → 2 ≤ (C i ∩ runs).card) :
    (∀ i, (E i \ N).Nonempty) ∧ N.card + runs.card / 2 ≤ 6 := by
  classical
  constructor
  · intro i
    apply sdiff_nonempty.2
    intro included
    have eN := card_le_card included
    have emin := four i
    have rmax : (C i ∩ runs).card ≤ runs.card := card_le_card inter_subset_right
    have full : (E i).card = 4 → 2 ≤ R := fun h => (two i h).trans (rmax.trans nr)
    cases red with
    | truncation _ slots twoBound =>
      have eqfour : (E i).card = 4 := by omega
      have := twoBound (full eqfour)
      omega
    | fullPath slots =>
      have eqfour : (E i).card = 4 := by omega
      have := full eqfour
      omega
    | fork slots g2 g3 g4 =>
      by_cases hz : R = 0
      · exact g2 hz i included
      by_cases hone : R = 1
      · have e5 : 5 ≤ (E i).card := by
          by_contra h
          have := full (by omega)
          omega
        have n5 : N.card = 5 := by omega
        exact g3 hone n5 i (eq_of_subset_of_card_le included (by omega))
      have rtwo : R = 2 := by omega
      have nfour : N.card = 4 := by omega
      have efour : (E i).card = 4 := by omega
      have rmin := two i efour
      have hcap : C i ∩ runs = runs :=
        eq_of_subset_of_card_le inter_subset_right (by omega)
      have allRuns : runs ⊆ C i := by
        rw [← hcap]
        exact inter_subset_left
      exact g4 rtwo nfour i allRuns (eq_of_subset_of_card_le included (by omega))
  · cases red <;> omega

/-- Gates G1--G4 yield a legal pin or conversion at each cluster, with at
least one unused position between every two selected positions. -/
theorem choose_pins_of_gates [Finite ι] (C E : ι → Finset α) (N runs : Finset α) (R : ℕ)
    (pos : α → ℕ) (separate : Pairwise fun i j => Disjoint (C i) (C j))
    (effective : ∀ i, E i ⊆ C i)
    (g1few : ∀ i, (C i ∩ runs).card ≤ 1 → 5 ≤ (E i).card)
    (g1many : ∀ i, 2 ≤ (C i ∩ runs).card → 4 ≤ (E i).card)
    (red : PinReduction C E N runs R) (nr : runs.card ≤ R)
    (positions : ∀ {i j a b}, a ∈ E i \ N → b ∈ E j \ N → pos a = pos b → a = b) :
    ∃ pins : ι → α, (∀ i, pins i ∈ E i \ N) ∧
      ∀ i j, i ≠ j → 2 ≤ Nat.dist (pos (pins i)) (pos (pins j)) := by
  have four (i) : 4 ≤ (E i).card := by
    by_cases h : (C i ∩ runs).card ≤ 1
    · have := g1few i h
      omega
    · exact g1many i (by omega)
  have two (i) (hi : (E i).card = 4) : 2 ≤ (C i ∩ runs).card := by
    by_contra h
    have := g1few i (by omega)
    omega
  obtain ⟨usable, budget⟩ := red.usable_budget nr four two
  exact choose_effective_pins C E N runs pos separate effective four two usable positions budget

end Seven.Transversal
