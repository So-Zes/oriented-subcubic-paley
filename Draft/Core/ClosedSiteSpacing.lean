module

public import Draft.Core.WordPinSites
public import Draft.Core.WordSiteStars
public import Draft.Core.ChoicePalettes
public import Draft.Core.ForkContacts

@[expose] public section

/-! # Separation of every fixed contact in a full closed word

An unmarked contact is a pinned middle or the retained branch neighbour.
Admissibility separates all pinned middles from each other and from
the branch. Every off-path contact at either leaf is consequently marked.
-/

namespace Seven.RunIndex.Selection

variable {ι : Type*} {P : RunIndex ι} (sel : P.Selection)

def Entire := ∀ k l, sel.range≠.truncation k l

end Seven.RunIndex.Selection

namespace Seven.LegCut

open Finset PathWord InducedClusters

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph)
    (same : SameSupport T.family.graph) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "R" => reduction T ctx d clean hK oH dH same
local notation "v" => atIndex sel

theorem branch_index (complete : sel.Entire) {x a : ℕ} (branch : br=some (x,a)) :
    sel.range=.fork sel.extent (pos sel x) := by
  cases sel with
  | full spec => cases branch; rfl
  | left | right => exact False.elim (complete _ _ rfl)

include ctx in
theorem closed_unmarked (complete : sel.Entire) (closed : C.openVariables=∅) {x a : ℕ}
    (on : x ∈ sites sel) (near : Nb G x a) (off : a ∉ sites sel) (unmarked : a ∉ C.arms) :
    (∃ p ∈ ps, p.middle=a) ∨ br=some (x,a) := by
  rcases word_contact T C ctx on near off with h | h | h | h | ⟨k,l,h,_⟩ | ⟨_,k,l,h,_⟩
  · exact False.elim (unmarked h)
  · exact Or.inl h
  · exact False.elim (notMem_empty _ (closed ▸ h))
  · exact Or.inr h
  · exact False.elim (complete k l h)
  · exact False.elim (complete k l h)

theorem unmarked_distance (ok : (R).Admissible ps) (complete : sel.Entire) (closed : C.openVariables=∅)
    {x y a b : ℕ} (xOn : x ∈ sites sel) (xa : Nb G x a) (aOff : a ∉ sites sel) (aFree : a ∉ C.arms)
    (yOn : y ∈ sites sel) (yb : Nb G y b) (bOff : b ∉ sites sel) (bFree : b ∉ C.arms)
    (different : pos sel x≠pos sel y) : 2≤Nat.dist (pos sel x) (pos sel y) := by
  rcases closed_unmarked T ctx C complete closed xOn xa aOff aFree with ⟨p,hp,rfl⟩ | xBranch <;>
    rcases closed_unmarked T ctx C complete closed yOn yb bOff bFree with ⟨q,hq,rfl⟩ | yBranch
  · exact pinned_distance T ctx d clean hK oH dH same ok hp hq xOn yOn xa.symm yb.symm different
  · have range := pinned_range T ctx d clean hK oH dH same ok hp xOn xa.symm
    rw [branch_index complete yBranch] at range
    exact range.2.2
  · have range := pinned_range T ctx d clean hK oH dH same ok hq yOn yb.symm
    rw [branch_index complete xBranch] at range
    rw [Nat.dist_comm]
    exact range.2.2
  · have eq := (Prod.mk.inj (Option.some.inj (xBranch.symm.trans yBranch))).1
    exact False.elim (different (congrArg (pos sel) eq))

theorem marked_at_end (ok : (R).Admissible ps) (complete : sel.Entire) (closed : C.openVariables=∅)
    {x a : ℕ} (on : x ∈ sites sel) (near : Nb G x a) (off : a ∉ sites sel) (end' : pos sel x=0 ∨ pos sel x=sel.extent) :
    a ∈ C.arms := by
  by_contra free
  rcases closed_unmarked T ctx C complete closed on near off free with ⟨p,hp,rfl⟩ | branch
  · have mid := sel.allowed_interior (pinned_range T ctx d clean hK oH dH same ok hp on near.symm)
    omega
  · have ⟨_,lo,hi,_⟩ := fork_indices (branch_index complete branch)
    omega

theorem marked_ends (ok : (R).Admissible ps) (complete : sel.Entire) (closed : C.openVariables=∅) :
    MoveFamily.Choices.MarkedLeaf G (sites sel) C.arms (v 0) ∧
    MoveFamily.Choices.MarkedLeaf G (sites sel) C.arms (v sel.extent) := by
  have positive := extent_pos sel
  obtain ⟨⟨a,b,first,af,bf⟩,⟨p,q,last,pf,qf⟩⟩ := endpoint_stars sel ctx
  have zero := entry_pos sel ctx (i:=0) (Nat.zero_le _)
  have top := entry_pos sel ctx (i:=sel.extent) le_rfl
  have front := entry_inside sel (i:=0) (Nat.zero_le _)
  have back := entry_inside sel (i:=sel.extent) le_rfl
  have aMark := marked_at_end T ctx d clean hK oH dH same C ok complete closed front first.nb₂ af (Or.inl zero)
  have bMark := marked_at_end T ctx d clean hK oH dH same C ok complete closed front first.nb₃ bf (Or.inl zero)
  have pMark := marked_at_end T ctx d clean hK oH dH same C ok complete closed back last.nb₂ pf (Or.inr top)
  have qMark := marked_at_end T ctx d clean hK oH dH same C ok complete closed back last.nb₃ qf (Or.inr top)
  exact ⟨⟨front,_,a,b,first,entry_inside sel (by omega),aMark,bMark⟩,
    ⟨back,_,p,q,last,entry_inside sel (Nat.sub_le ..),pMark,qMark⟩⟩

end Seven.LegCut
