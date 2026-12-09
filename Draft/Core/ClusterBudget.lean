module

public import Draft.Core.ClusterPositions

@[expose] public section

/-!
# Effective elements and the run budget

A cluster with only four effective elements must contain two run arcs. They
need not themselves be effective. Disjointness of the full clusters makes this
a bound on the total number of four-element exceptions.

In a subfamily of size j, removing forbidden elements from the union loses at
most their global count. The remaining sites therefore meet the density bound
of `cluster_positions_nat` whenever the combined loss is at most six.
-/

namespace Seven.Transversal

open Finset

variable {ι α : Type*} [DecidableEq α]

/-- The gain of five effective elements per cluster can fall short by at most
half the global number of runs. -/
theorem effective_count (C E : ι → Finset α) (runs : Finset α)
    (separate : Pairwise fun i j => Disjoint (C i) (C j))
    (effective : ∀ i, E i ⊆ C i) (four : ∀ i, 4 ≤ (E i).card)
    (twoRuns : ∀ i, (E i).card = 4 → 2 ≤ (C i ∩ runs).card) (J : Finset ι) :
    5 * J.card ≤ (J.biUnion E).card + runs.card / 2 := by
  classical
  let small := J.filter fun i => (E i).card = 4
  have dr : (small : Set ι).PairwiseDisjoint (fun i => C i ∩ runs) :=
    fun _ _ _ _ h => (separate h).mono inter_subset_left inter_subset_left
  have de : (J : Set ι).PairwiseDisjoint E :=
    fun i _ j _ h => (separate h).mono (effective i) (effective j)
  have within : small.biUnion (fun i => C i ∩ runs) ⊆ runs := by
    intro a ha
    obtain ⟨i, _, hi⟩ := mem_biUnion.1 ha
    exact (mem_inter.1 hi).2
  have runBound : 2 * small.card ≤ runs.card := calc
    2 * small.card = ∑ _i ∈ small, (2 : ℕ) := by simp [mul_comm]
    _ ≤ ∑ i ∈ small, (C i ∩ runs).card :=
      sum_le_sum fun i hi => twoRuns i (mem_filter.1 hi).2
    _ = (small.biUnion fun i => C i ∩ runs).card := (card_biUnion dr).symm
    _ ≤ runs.card := card_le_card within
  have missing : (∑ i ∈ J, if (E i).card = 4 then 1 else 0) = small.card :=
    (card_filter _ J).symm
  have total : 5 * J.card ≤ ∑ i ∈ J, ((E i).card + if (E i).card = 4 then 1 else 0) := calc
    5 * J.card = ∑ _i ∈ J, (5 : ℕ) := by simp [mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      have := four i
      split <;> omega
  rw [sum_add_distrib, ← card_biUnion de, missing] at total
  omega

/-- Apply the gates and the forbidden-element budget of section 13.6 to
select an effective mark or run from each cluster, at pairwise nonconsecutive
positions along the path. Only the positions of usable elements must be injective. -/
theorem choose_effective_pins [Finite ι] (C E : ι → Finset α) (forbidden runs : Finset α)
    (pos : α → ℕ) (separate : Pairwise fun i j => Disjoint (C i) (C j))
    (effective : ∀ i, E i ⊆ C i) (four : ∀ i, 4 ≤ (E i).card)
    (twoRuns : ∀ i, (E i).card = 4 → 2 ≤ (C i ∩ runs).card)
    (usable : ∀ i, (E i \ forbidden).Nonempty)
    (positions : ∀ {i j a b}, a ∈ E i \ forbidden → b ∈ E j \ forbidden →
      pos a = pos b → a = b)
    (budget : forbidden.card + runs.card / 2 ≤ 6) :
    ∃ pins : ι → α, (∀ i, pins i ∈ E i \ forbidden) ∧
      ∀ i j, i ≠ j → 2 ≤ Nat.dist (pos (pins i)) (pos (pins j)) := by
  classical
  let legal (i : ι) := E i \ forbidden
  let sites (i : ι) := (legal i).image pos
  have unionLegal (J : Finset ι) : J.biUnion legal = J.biUnion E \ forbidden := by
    ext a
    simp only [mem_biUnion, legal, mem_sdiff]
    constructor
    · rintro ⟨i, hi, he, hn⟩
      exact ⟨⟨i, hi, he⟩, hn⟩
    · rintro ⟨⟨i, hi, he⟩, hn⟩
      exact ⟨i, hi, he, hn⟩
  have site_count (J : Finset ι) : (J.biUnion sites).card = (J.biUnion legal).card := by
    change (J.biUnion fun i => (legal i).image pos).card = _
    rw [← biUnion_image]
    apply card_image_of_injOn
    intro a ha b hb hab
    obtain ⟨i, _, hi⟩ := mem_biUnion.1 ha
    obtain ⟨j, _, hj⟩ := mem_biUnion.1 hb
    exact positions hi hj hab
  have density (J : Finset ι) : 5 * J.card ≤ (J.biUnion sites).card + 6 := by
    rw [site_count, unionLegal]
    have total := effective_count C E runs separate effective four twoRuns J
    have lost := card_le_card_sdiff_add_card (s := J.biUnion E) (t := forbidden)
    omega
  obtain ⟨f, hf, hdist⟩ := cluster_positions_nat sites (fun i => (usable i).image pos) density
  have pick (i : ι) : ∃ a ∈ legal i, pos a = f i := mem_image.1 (hf i)
  choose pins hp heq using pick
  refine ⟨pins, hp, ?_⟩
  intro i j hij
  rw [heq i, heq j]
  exact hdist i j hij

end Seven.Transversal
