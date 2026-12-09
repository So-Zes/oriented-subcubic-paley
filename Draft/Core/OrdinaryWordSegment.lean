module

public import Draft.Core.ClosedSiteSpacing

@[expose] public section

/-! # Ordinary segments with open variables elsewhere on the tree path

In the prefix of a truncation every surviving exterior contact occurs
at or beyond its distinguished run. In either full selection the only
additional fixed contact is the retained branch port. Isolated M/P
letters therefore persist on any segment avoiding the open contacts.
-/

namespace Seven.PinRange

def BeforeRun (r : PinRange) (i : ℕ) : Prop := match r with
  | .truncation k _ => i<k
  | _ => True

end Seven.PinRange

namespace Seven.LegCut

open Finset PathWord InducedClusters

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph)
    (same : SameSupport T.family.graph) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "R" => reduction T ctx d clean hK oH dH same
local notation "I" => legs.runIndex girth
local notation "N" => u :: (mid ++ [w])

theorem branch_in_segment {x a : ℕ} (before : sel.range.BeforeRun (pos sel x)) (branch : br=some (x,a)) :
    sel.range=.fork sel.extent (pos sel x) := by
  have atBranch : (I).branch=some ((N).idxOf x) := by cases branch; rfl
  cases sel with
  | full spec => cases branch; rfl
  | left e s =>
    have lo := s.eligible.2 _ atBranch
    change (N).idxOf x<(I).lo e at before
    omega
  | right e s =>
    have hi := s.eligible.2 _ atBranch
    change (I).length-(N).idxOf x<(I).length-(I).hi e at before
    omega

include ctx in
theorem unmarked_in_segment {x a : ℕ} (on : x ∈ sites sel) (near : Nb G x a) (off : a ∉ sites sel)
    (unmarked : a ∉ C.arms) (notOpen : a ∉ C.openVariables) (before : sel.range.BeforeRun (pos sel x)) :
    (∃ p ∈ ps, p.middle=a) ∨ br=some (x,a) := by
  rcases word_contact T C ctx on near off with h | h | h | h | ⟨k,l,range,last,_,_⟩ | ⟨_,k,l,range,after,_⟩
  · exact False.elim (unmarked h)
  · exact Or.inl h
  · exact False.elim (notOpen h)
  · exact Or.inr h
  · have ord := (sel.anchor_start range).2.1
    rw [range] at before
    change pos sel x<k at before
    omega
  · rw [range] at before
    change pos sel x<k at before
    omega

theorem segment_spacing (ok : (R).Admissible ps) {x y a b : ℕ}
    (xOn : x ∈ sites sel) (xa : Nb G x a) (aOff : a ∉ sites sel) (aFree : a ∉ C.arms) (aClosed : a ∉ C.openVariables)
    (xRoom : sel.range.BeforeRun (pos sel x)) (yOn : y ∈ sites sel) (yb : Nb G y b) (bOff : b ∉ sites sel)
    (bFree : b ∉ C.arms) (bClosed : b ∉ C.openVariables) (yRoom : sel.range.BeforeRun (pos sel y))
    (different : pos sel x≠pos sel y) : 2≤Nat.dist (pos sel x) (pos sel y) := by
  rcases unmarked_in_segment T ctx C xOn xa aOff aFree aClosed xRoom with ⟨p,hp,rfl⟩ | xBranch <;>
    rcases unmarked_in_segment T ctx C yOn yb bOff bFree bClosed yRoom with ⟨q,hq,rfl⟩ | yBranch
  · exact pinned_distance T ctx d clean hK oH dH same ok hp hq xOn yOn xa.symm yb.symm different
  · have range := pinned_range T ctx d clean hK oH dH same ok hp xOn xa.symm
    rw [branch_in_segment yRoom yBranch] at range
    exact range.2.2
  · have range := pinned_range T ctx d clean hK oH dH same ok hq yOn yb.symm
    rw [branch_in_segment xRoom xBranch] at range
    rw [Nat.dist_comm]
    exact range.2.2
  · exact False.elim (different (congrArg (pos sel) (Prod.mk.inj (Option.some.inj (xBranch.symm.trans yBranch))).1))

end Seven.LegCut
