module

public import Draft.Core.RetainedBranch
public import Draft.Core.ForkContacts
public import Draft.Core.ForkLocalPositions
public import Draft.Core.SelectedWordSigns
public import Draft.Core.WordSiteStars
public import Draft.Core.ChoicePalettes

@[expose] public section

/-! # The single surviving contact at the central vertex of the retained fork -/

namespace Seven.LegCut

open Finset PathWord MoveFamily.Choices

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G}

section

variable (complete : (legs.runIndex girth).FullRuns)
local notation "S" => @RunIndex.Selection.full (ℕ × ℕ) (legs.runIndex girth) complete
local notation "v" => atIndex (legs:=legs) (girth:=girth) S
private theorem fork_vertex {d b : ℕ} (range : (S).range=.fork d b) : TreeBranch G K (v b) := by
  cases br with
  | none => contradiction
  | some pair =>
    obtain ⟨z,q⟩ := pair
    let selected := @RunIndex.Selection.full (ℕ × ℕ) (legs.runIndex girth) complete
    have atB : pos selected z=b := (PinRange.fork.inj
      (show PinRange.fork selected.extent (pos selected z)=.fork d b from range)).2
    have on : z ∈ u::(mid++[w]) := by simp [legs.shape.1]
    have equal := (pos_spec selected on).2
    rw [atB] at equal
    exact equal.symm ▸ legs.shape.2.2.2.2.1

end

variable {sel : (legs.runIndex girth).Selection}

private theorem selected_fork_vertex {d b : ℕ} (range : sel.range=.fork d b) : TreeBranch G K (atIndex sel b) := by
  cases sel with
  | full complete => exact fork_vertex (legs:=legs) (girth:=girth) complete range
  | left | right => contradiction

variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "v" => atIndex sel

theorem fork_port {d b : ℕ} (range : sel.range=.fork d b) {xs : List ℕ} {last : ℕ} :
    ∃ p ∉ C.openVariables, ∀ g : ℕ → Colour,
      (C.word (zone sel) ctx.oriented xs last).palette g (v b)=row (RouteIndex.bond G v (b-1)) (g p) := by
  obtain ⟨_,positive,hi,_⟩ := fork_indices range
  have extent := fork_extent range
  obtain ⟨p,whereAt⟩ := interior_star sel ctx positive (by omega : b<sel.extent)
  obtain ⟨x,y,star,_,_⟩ := whereAt.2.2
  have inside := (selected_fork_vertex range).neighbour_mem star.nb₃
  have fixed : p ∉ C.openVariables := fun h => (zone sel).outside p (mem_sdiff.1 h).1 inside
  have raw : p ∉ C.arms := by
    rintro mark
    obtain ⟨m,hm,rfl⟩ := mem_image.1 mark
    exact (C.occurrence ctx.oriented hm).2.2.1 inside
  obtain ⟨direction,turn⟩ := internal_signs sel ctx positive (by omega) star.nb₃.symm
  refine ⟨p,fixed,?_⟩
  intro g
  have localRow := C.inner_palette (xs:=xs) (last:=last) (f:=g) (zone sel) ctx.oriented (a:=p) whereAt
  apply localRow.trans
  unfold MarkedArms.contact
  split
  · rename_i present
    exact (raw present).elim
  · rw [direction,←turn]

end Seven.LegCut
