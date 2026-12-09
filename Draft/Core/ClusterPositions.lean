module

public import Draft.Core.Transversal

@[expose] public section

/-!
# Selecting pins from clusters

The run budget in Proposition 13.6 gives five positions per cluster with a
total deficit of at most six. Among nonempty classes, only one pair of classes
can fail the bound of Lemma 13.3. The shift of the first pair partition can be
chosen to accommodate that pair.
-/

namespace Seven.Transversal

open Finset

variable {ι : Type*}

/-- Among four different positions, the least can be made the only occupied
site of its block. The other three then use at least two more blocks. -/
private theorem four_sites (s : Finset ℤ) (h : s.card = 4) :
    ∃ k, 3 ≤ (s.image (block k)).card := by
  have hs : s.Nonempty := card_pos.1 (by omega)
  let a := s.min' hs
  let k := 1 - a
  have ha : a ∈ s := min'_mem s hs
  have alone : block k a ∉ (s.erase a).image (block k) := by
    intro hmem
    obtain ⟨x, hx, heq⟩ := mem_image.1 hmem
    obtain ⟨hne, hxs⟩ := mem_erase.1 hx
    have hle : a ≤ x := min'_le s x hxs
    change (x + (1 - a)) / 2 = (a + (1 - a)) / 2 at heq
    omega
  have capacity := blocks_capacity k (s.erase a)
  rw [card_erase_of_mem ha, h] at capacity
  have reunite : s.image (block k) = insert (block k a) ((s.erase a).image (block k)) := by
    rw [← image_insert, insert_erase ha]
  refine ⟨k, ?_⟩
  rw [reunite, card_insert_of_notMem alone]
  omega

private theorem exceptional_pair (V : ι → Finset ℤ) (occupied : ∀ i, (V i).Nonempty)
    {J : Finset ι} (density : 5 * J.card ≤ (J.biUnion V).card + 6)
    (exceptional : ¬ 4 * J.card ≤ (J.biUnion V).card + 3) :
    J.card = 2 ∧ (J.biUnion V).card = 4 := by
  by_cases h : J.card = 1
  · obtain ⟨i, rfl⟩ := card_eq_one.1 h
    have hp := card_pos.2 (occupied i)
    simp only [card_singleton, singleton_biUnion, mul_one] at exceptional
    omega
  · omega

/-- The uniform selection step of Proposition 13.6, including its tight
two-cluster case. The cardinality assumptions concern unions of actual sites. -/
theorem cluster_positions [Finite ι] (V : ι → Finset ℤ) (occupied : ∀ i, (V i).Nonempty)
    (density : ∀ J : Finset ι, 5 * J.card ≤ (J.biUnion V).card + 6) :
    ∃ f : ι → ℤ, (∀ i, f i ∈ V i) ∧ ∀ i j, i ≠ j → 2 ≤ |f i - f j| := by
  classical
  by_cases big : ∀ J : Finset ι, 4 * J.card ≤ (J.biUnion V).card + 3
  · exact nonadjacent_representatives V big
  obtain ⟨J, hbad⟩ := Classical.not_forall.mp big
  obtain ⟨hJ, hsites⟩ := exceptional_pair V occupied (density J) hbad
  obtain ⟨k, hk⟩ := four_sites (J.biUnion V) hsites
  apply nonadjacent_of_block_count k V
  intro K
  by_cases h : 4 * K.card ≤ (K.biUnion V).card + 3
  · have := blocks_capacity k (K.biUnion V)
    omega
  obtain ⟨hK, hsites'⟩ := exceptional_pair V occupied (density K) h
  have hUnion := density (J ∪ K)
  rw [union_biUnion] at hUnion
  have capacity := card_union_le (J.biUnion V) (K.biUnion V)
  have hj : J = J ∪ K := eq_of_subset_of_card_le subset_union_left (by omega)
  have hj' : K = J ∪ K := eq_of_subset_of_card_le subset_union_right (by omega)
  have heq := hj.trans hj'.symm
  subst K
  omega

/-- Natural-number indices for positions on the path of Proposition 12.1. -/
theorem cluster_positions_nat [Finite ι] (V : ι → Finset ℕ) (occupied : ∀ i, (V i).Nonempty)
    (density : ∀ J : Finset ι, 5 * J.card ≤ (J.biUnion V).card + 6) :
    ∃ f : ι → ℕ, (∀ i, f i ∈ V i) ∧ ∀ i j, i ≠ j → 2 ≤ Nat.dist (f i) (f j) := by
  classical
  let W (i : ι) := (V i).image Int.ofNat
  have hd (J : Finset ι) : 5 * J.card ≤ (J.biUnion W).card + 6 := by
    have eqn : J.biUnion W = (J.biUnion V).image Int.ofNat := biUnion_image.symm
    rw [eqn, card_image_of_injective _ (by intro x y h; exact Int.ofNat.inj h)]
    exact density J
  obtain ⟨g, gmem, gdist⟩ := cluster_positions W (fun i => (occupied i).image _) hd
  have realize (i : ι) : ∃ n, n ∈ V i ∧ (n : ℤ) = g i := mem_image.1 (gmem i)
  choose f fmem hf using realize
  refine ⟨f, fmem, ?_⟩
  intro i j hne
  have gap := gdist i j hne
  rw [← hf i, ← hf j] at gap
  by_cases hle : f i ≤ f j
  · rw [Nat.dist_eq_sub_of_le hle]
    rw [abs_of_nonpos (by omega)] at gap
    omega
  · rw [Nat.dist_eq_sub_of_le_right (by omega)]
    rw [abs_of_nonneg (by omega)] at gap
    omega

end Seven.Transversal
