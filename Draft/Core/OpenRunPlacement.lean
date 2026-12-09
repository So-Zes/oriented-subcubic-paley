module

public import Draft.Core.WordPinSites
public import Draft.Core.OpenMoveVariables

@[expose] public section

/-! # The distinguished and spanning runs stay open

A converted pin must have an allowed owner position in the actual
selection. A spanning run is charged to its far leaf, and the
distinguished run of a truncation is charged to its first site.
-/

namespace Seven.LegCut

open Finset PathWord InducedClusters

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph)
    (same : SameSupport T.family.graph) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "R" => reduction T ctx d clean hK oH dH same
local notation "B" => slots T ctx
local notation "I" => legs.runIndex girth
local notation "N" => u :: (mid ++ [w])

theorem conversion_allowed (ok : (R).Admissible ps) {m : LegMove} (hm : m ∈ T.family.moves) {side : Bool}
    (converted : C.mode m=some side) : sel.range.Allows (place sel m) := by
  have hp := C.selected m hm side converted
  obtain ⟨n,hn,eq⟩ := (B).source (mem_sdiff.1 (ok.usable _ hp)).1
  have atN : (m.pin side).middle ∈ n.arms := by rw [←eq]; exact n.pin_arm _
  have shared := T.family.private_arms m hm n hn _ (m.pin_arm side) atN
  subst n
  have accepted := ok.position _ hp
  rw [←eq] at accepted
  change sel.range.Allows ((B).position ((B).pin m)) at accepted
  rwa [(B).pin_position hm] at accepted

theorem stays_open (ok : (R).Admissible ps) {m : LegMove} (hm : m ∈ T.family.moves) (pair : m.first≠m.last)
    (forbid : ¬sel.range.Allows (place sel m)) : m ∈ C.openRuns := by
  refine mem_filter.2 ⟨hm,pair,?_⟩
  cases mode : C.mode m with
  | none => rfl
  | some s => exact False.elim (forbid (conversion_allowed T ctx d clean hK oH dH same C ok hm mode))

theorem spanning_open (ok : (R).Admissible ps) {m : LegMove} (hm : m ∈ T.family.moves) (pair : m.first≠m.last)
    (lo : min (pos sel m.firstSite) (pos sel m.lastSite)=0)
    (hi : max (pos sel m.firstSite) (pos sel m.lastSite)=sel.extent) : m ∈ C.openRuns := by
  apply stays_open T ctx d clean hK oH dH same C ok hm pair
  intro allowed
  have atLeaf := (places sel m).1
  rw [ite_eq_left lo,hi] at atLeaf
  exact (Nat.lt_irrefl _) (atLeaf ▸ (sel.allowed_interior allowed).2)

theorem distinguished_open (ok : (R).Admissible ps) {k l : ℕ} (range : sel.range=.truncation k l) :
    ∃ m ∈ C.openRuns, min (pos sel m.firstSite) (pos sel m.lastSite)=k ∧
      max (pos sel m.firstSite) (pos sel m.lastSite)=l := by
  obtain ⟨positive,_,_,e,anchor,whereAt⟩ := sel.anchor_start range
  have key : e ∈ ArmZone.pairs G (arms sel) := by
    obtain ⟨arc,left,right⟩ := mem_filter.1 (show e ∈ legPairs G K N from (sel.anchor_spec anchor).1)
    exact mem_filter.2 ⟨arc,(mem_arms sel _).2 ⟨left,Or.inr ⟨e,anchor,Or.inl rfl⟩⟩,
      (mem_arms sel _).2 ⟨right,Or.inr ⟨e,anchor,Or.inr rfl⟩⟩⟩
  obtain ⟨m,hm,eq⟩ := T.complete e (ArmZone.mem_keys.2 (Or.inr key))
  subst e
  have pair := ctx.oriented.ne_of_nb (Nb.of_mem (mem_filter.1 key).1)
  obtain ⟨_,low,high⟩ := pair_indices T ctx d clean hm pair
  rw [low,high] at whereAt
  have atK : pos sel m.firstSite=k ∨ pos sel m.lastSite=k := by
    rcases le_total ((N).idxOf m.firstSite) ((N).idxOf m.lastSite) with ord | ord
    · simpa only [pos,min_eq_left ord,max_eq_right ord] using whereAt
    · have rev := whereAt.symm
      simpa only [pos,min_eq_right ord,max_eq_left ord] using rev
  have choices := run_shape T ctx d clean hm pair
  rw [range] at choices
  change (_=k ∧ _=l) ∨ (_=0 ∧ _<k) at choices
  rcases choices with hit | early
  · refine ⟨m,stays_open T ctx d clean hK oH dH same C ok hm pair ?_,hit⟩
    intro allowed
    have atStart := (places sel m).1
    rw [hit.1,ite_eq_right (Nat.ne_of_gt positive)] at atStart
    rw [range,atStart] at allowed
    change 0<k ∧ k+2≤k at allowed
    omega
  · exact False.elim (by omega)

end Seven.LegCut
