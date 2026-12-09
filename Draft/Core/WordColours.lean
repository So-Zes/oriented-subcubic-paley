module

public import Draft.Parts.Arcs.Labels
public import Draft.Core.PaletteBridge

@[expose] public section

/-!
# Label sets of a marked or pinned arm

Use the bit table of the Paley tournament for three small row and mark
checks. Arbitrary front sets are treated by monotonicity from a two- or
three-element subset.
-/

namespace Seven.PathWord

open Finset

abbrev Colour := Fin 7
abbrev Colours := Finset Colour

/-- The row or column of the Paley incidence table at an exterior colour. -/
def row (s : Bool) (a : Colour) : Colours :=
  univ.filter fun b => if s then Slice.Arc a.val b.val else Slice.Arc b.val a.val

@[simp] theorem mem_row {s : Bool} {a b : Colour} : b ∈ row s a ↔ incident s a b := by
  cases s <;> simp [row, palette_arc_iff]

/-- A front reaches y if a permitted current colour can send the prescribed
incidence to y. -/
def spread (s : Bool) (U : Colours) : Colours := U.biUnion (row s)

@[simp] theorem mem_spread {s : Bool} {U : Colours} {b : Colour} :
    b ∈ spread s U ↔ ∃ a ∈ U, incident s a b := by
  simp [spread]

private theorem row_table : ∀ (s : Bool) (a b c : Colour), (row s a).card = 3 ∧
    (a ≠ b → 5 ≤ (row s a ∪ row s b).card) ∧
    (a ≠ b → a ≠ c → b ≠ c → 6 ≤ (row s a ∪ row s b ∪ row s c).card) := by
  decide +kernel

theorem row_card (s : Bool) (a : Colour) : (row s a).card = 3 := (row_table s a a a).1

theorem spread_five (s : Bool) {U : Colours} (h : 2 ≤ U.card) : 5 ≤ (spread s U).card := by
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.1 h
  apply le_trans ((row_table s a b a).2.1 ab)
  exact card_le_card (union_subset (subset_biUnion_of_mem (row s) ha)
    (subset_biUnion_of_mem (row s) hb))

theorem spread_six (s : Bool) {U : Colours} (h : 3 ≤ U.card) : 6 ≤ (spread s U).card := by
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.1 h
  apply le_trans ((row_table s a b c).2.2 ab ac bc)
  exact card_le_card (union_subset (union_subset (subset_biUnion_of_mem (row s) ha)
    (subset_biUnion_of_mem (row s) hb)) (subset_biUnion_of_mem (row s) hc))

/-- Mark q→a→r by the reverse arc r→q. The arm has incidence s to the
path vertex whose colour belongs to this set. -/
def mark (q r : Colour) (s : Bool) : Colours :=
  univ.filter fun x => ∃ a : Colour, Slice.Arc q.val a.val ∧ Slice.Arc a.val r.val ∧ x ∈ row s a

@[simp] theorem mem_mark {q r x : Colour} {s : Bool} :
    x ∈ mark q r s ↔ ∃ a : Colour, paley q a ∧ paley a r ∧ incident s a x := by
  simp [mark, palette_arc_iff]

private theorem mark_table : ∀ (q r : Colour) (s : Bool), Slice.Arc r.val q.val →
    (mark q r s).card = 5 := by
  decide +kernel

theorem mark_card {q r : Colour} (s : Bool) (reverse : paley r q) : (mark q r s).card = 5 :=
  mark_table q r s ((palette_arc_iff r q).2 reverse)

/-- Basic palette count, including the empty intersection case. -/
theorem inter_count (U V : Colours) : U.card + V.card ≤ 7 + (U ∩ V).card := by
  have h := card_union_add_card_inter U V
  have part : (U ∪ V).card ≤ 7 := by simpa using card_le_univ (U ∪ V)
  omega

/-- At a leaf the two marked arms together leave at least three colours. -/
theorem leaf_marks {q r u v : Colour} (s t : Bool) (rq : paley r q) (vu : paley v u) :
    3 ≤ (mark q r s ∩ mark u v t).card := by
  have h := inter_count (mark q r s) (mark u v t)
  rw [mark_card s rq, mark_card t vu] at h
  omega

end Seven.PathWord
