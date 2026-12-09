module

public import Draft.Core.SelectedWordSigns
public import Draft.Core.MoveWords
public import Draft.Core.WordNormalization
public import Draft.Core.WordIntervals

@[expose] public section

/-! # Half-open intervals in a normalized signed word -/

namespace Seven.LegCut

open PathWord

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable {T : MoveCatalog G K (sites sel) (arms sel)} (ctx : TreeContext G K) {ps : List ArcPin}
    (C : T.family.Choices ps)
local notation "v" => atIndex sel

theorem word_chart {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel) (Y : ColourChange) :
    WordChart (Y.word (C.word (zone sel) ctx.oriented xs last)).path last sel.extent v
      (fun j => Y.sign (RouteIndex.bond G v j)) := by
  have total : xs.length=sel.extent := by
    have lengths := congrArg List.length order
    rw [List.length_append,List.length_singleton,nodes_length] at lengths
    omega
  have length : (Y.word (C.word (zone sel) ctx.oriented xs last)).path.length=sel.extent := by
    change (List.map _ (signedPath G last xs)).length=_
    rw [List.length_map,signed_length,total]
  refine ⟨length,?_,?_⟩
  · have bound : sel.extent<(xs++[last]).length := by simp [total]
    have same := (getElem_congr order (rfl : sel.extent=sel.extent) bound).trans (entry_eq sel sel.extent le_rfl)
    rw [List.getElem_append_right (by omega)] at same
    simpa only [total,Nat.sub_self,List.getElem_cons_zero] using same
  · intro i hi
    have small : i<xs.length := by omega
    let sign (p : ℕ × Bool) := (p.1,Y.sign p.2)
    have bound : i<((signedPath G last xs).map sign).length := by simpa only [List.length_map,signed_length] using small
    exact (List.getElem_map sign (l:=signedPath G last xs) (h:=bound)).trans (congrArg sign (word_bond sel order small))

end Seven.LegCut
