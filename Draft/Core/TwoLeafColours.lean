module

public import Draft.Core.WordColours

@[expose] public section

/-!
# Restoring the colours at two adjacent leaves

Each leaf meets two marked arms. At least three colours are available at
each end. The colours reachable from the first set have size at least six,
so they meet the three-colour set at the second end, in either orientation.
-/

namespace Seven
open PathWord

/-- The two selected leaf colours are simultaneous; the label at each marked
arm can then be chosen independently. -/
theorem choose_two_leaf_labels (q r : Bool → Bool → Fin 7) (s : Bool → Bool → Bool)
    (d : Bool) (reverse : ∀ i j, paley (r i j) (q i j)) :
    ∃ f : Bool → Fin 7, incident d (f false) (f true) ∧ ∀ i j, ∃ a,
      paley (q i j) a ∧ paley a (r i j) ∧ incident (s i j) a (f i) := by
  let U (i : Bool) := mark (q i false) (r i false) (s i false) ∩
    mark (q i true) (r i true) (s i true)
  have large (i : Bool) : 3 ≤ (U i).card :=
    leaf_marks _ _ (reverse i false) (reverse i true)
  have lower := spread_six d (large false)
  have total := inter_count (spread d (U false)) (U true)
  have second := large true
  obtain ⟨y,hy⟩ := Finset.card_pos.1 (show 0 < (spread d (U false) ∩ U true).card by omega)
  obtain ⟨reach,ok⟩ := Finset.mem_inter.1 hy
  obtain ⟨x,hx,xy⟩ := mem_spread.1 reach
  let f : Bool → Colour := fun b => if b then y else x
  have fit (i : Bool) : f i ∈ U i := by cases i <;> assumption
  refine ⟨f,xy,?_⟩
  intro i j
  obtain ⟨left,right⟩ := Finset.mem_inter.1 (fit i)
  cases j
  · exact mem_mark.1 left
  · exact mem_mark.1 right

end Seven
