module

public import Draft.Core.FourPole

@[expose] public section

/-!
# Separations inside the exterior of a four-pole

Each proper nonempty shore in the exterior has at least two cut edges left
after deletion. A cut of exactly two which leaves two vertices on each side
partitions the original four boundary edges into two pairs.
-/

namespace Seven

variable {V : Type*} [DecidableEq V] {A J : Finset (V × V)} {B X Y : Finset V}

theorem cut_inside_partition (sub : Y ⊆ B) :
    cut (inside A B) Y = cut A Y ∩ cut A (B \ Y) := by
  ext e
  simp only [mem_cut, mem_inside, Finset.mem_inter, Finset.mem_sdiff]
  have left : e.1 ∈ Y → e.1 ∈ B := fun hy => sub hy
  have right : e.2 ∈ Y → e.2 ∈ B := fun hy => sub hy
  tauto

/-- The cut of a subdivided shore, counted from the ambient graph. -/
theorem exterior_partition_count (A : Finset (V × V)) (sub : Y ⊆ B) :
    (cut A B).card + 2 * (cut (inside A B) Y).card =
      (cut A Y).card + (cut A (B \ Y)).card := by
  have dis : Disjoint Y (B \ Y) :=
    Finset.disjoint_left.2 fun _ hy hd => (Finset.mem_sdiff.1 hd).2 hy
  have h := card_cut_union_disjoint A dis
  rwa [Finset.union_sdiff_of_subset sub, ← cut_inside_partition sub] at h

theorem inside_eq_under_agreement (same : inside J B = inside A B) (sub : Y ⊆ B) :
    inside J Y = inside A Y := by
  have nested (H : Finset (V × V)) : inside (inside H B) Y = inside H Y := by
    ext e
    simp only [mem_inside]
    exact ⟨fun k => ⟨k.1.1, k.2⟩, fun k => ⟨⟨k.1, sub k.2.1, sub k.2.2⟩, k.2⟩⟩
  rw [← nested J, same, nested]

theorem C4C.cut_bounds_away (h : C4C A) (sub : X ⊆ supp A) (large : 2 ≤ X.card)
    (old : Y ⊆ supp A \ X) (nonempty : Y.Nonempty) :
    3 ≤ (cut A Y).card ∧ (2 ≤ Y.card → 4 ≤ (cut A Y).card) := by
  have inc : Y ⊆ supp A := old.trans Finset.sdiff_subset
  have room : Y.card + 2 ≤ (supp A).card := by
    have := Finset.card_le_card old
    have := Finset.card_sdiff_add_card_eq_card sub
    omega
  have strict : Y ⊂ supp A := Finset.ssubset_iff_subset_ne.2 ⟨inc, by
    rintro eq
    rw [eq] at room
    omega⟩
  exact ⟨h.three _ strict nonempty, fun pair => h.four Y inc pair room⟩

/-- The exterior is bridgeless. The at-least-three condition on its order
ensures that one part of every partition has two vertices. -/
theorem C4C.fourPole_exterior_two (h : C4C A) (sub : X ⊆ supp A) (large : 2 ≤ X.card)
    (room : 3 ≤ (supp A \ X).card) (four : (cut A X).card = 4)
    (old : Y ⊂ supp A \ X) (nonempty : Y.Nonempty) :
    2 ≤ (cut (inside A (supp A \ X)) Y).card := by
  have inc := (Finset.ssubset_iff_subset_ne.1 old).1
  have other := Finset.sdiff_nonempty_of_card_lt_card (Finset.card_lt_card old)
  have low := h.cut_bounds_away sub large inc nonempty
  have low' := h.cut_bounds_away sub large Finset.sdiff_subset other
  have ly := low.1
  have lz := low'.1
  have partition := exterior_partition_count A inc
  rw [cut_compl, four] at partition
  have size := Finset.card_sdiff_add_card_eq_card inc
  by_cases y₂ : 2 ≤ Y.card
  · have := low.2 y₂
    omega
  · have := low'.2 (by omega)
    omega

/-- When neither side of an exterior two-cut is a singleton, both sides are
four-poles in the original graph and each receives two old boundary edges. -/
theorem C4C.fourPole_exterior_pair (h : C4C A) (sub : X ⊆ supp A) (large : 2 ≤ X.card)
    (four : (cut A X).card = 4) (old : Y ⊆ supp A \ X)
    (pair : 2 ≤ Y.card) (other : 2 ≤ ((supp A \ X) \ Y).card)
    (two : (cut (inside A (supp A \ X)) Y).card = 2) :
    (cut A Y).card = 4 ∧ (cut A ((supp A \ X) \ Y)).card = 4 ∧
      (cut A X ∩ cut A Y).card = 2 := by
  have ly := (h.cut_bounds_away sub large old (Finset.card_pos.1 (by omega))).2 pair
  have nz : ((supp A \ X) \ Y).Nonempty := Finset.card_pos.1 (by omega)
  have lz := (h.cut_bounds_away sub large Finset.sdiff_subset nz).2 other
  have part := exterior_partition_count A old
  rw [cut_compl, four, two] at part
  have dis : Disjoint X Y :=
    Finset.disjoint_left.2 fun _ hx hy => (Finset.mem_sdiff.1 (old hy)).2 hx
  have complement : (supp A \ (X ∪ Y)) = (supp A \ X) \ Y := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
    tauto
  have same := cut_compl (A := A) (X := X ∪ Y)
  rw [complement] at same
  have balance := card_cut_union_disjoint A dis
  rw [← same, four] at balance
  omega

end Seven
