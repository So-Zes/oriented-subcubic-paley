module

public import Draft.Core.SelectedWordSigns
public import Draft.Core.NormalizedLetters
public import Draft.Core.RunIntervalGeometry

@[expose] public section

/-! # Every intermediate port of the truncated run carries its exterior label -/

namespace Seven.LegCut

open Finset PathWord MoveFamily.Choices

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "I" => legs.runIndex girth
local notation "N" => u :: (mid++[w])
local notation "v" => atIndex sel
local notation "V" => sites sel

include ctx in
theorem retained_between {n : ℕ} (failure : CoreFailure n G) (S : Stmt.ObstructionTheorem) (ends : ShortAfterErase)
    {k l i a : ℕ} (shape : sel.range=.truncation k l) (before : k < i) (after : i<l) (edge : Nb G a (v i)) :
    a ∉ arms sel := by
  intro deleted
  have length := sel.truncation_extent shape
  have hi : i<sel.extent := by omega
  have posI := entry_pos sel ctx hi.le
  have idx := full_index sel ctx
  have pure := idx.internal i (hi.trans_le sel.extent_le) (by omega)
  obtain ⟨visible,key⟩ := (mem_arms sel _).1 deleted
  have exterior := (mem_legArms.1 visible).1
  have unique (z : ℕ) (on : z ∈ N) (near : Nb G a z) : z=v i :=
    failure.arm_at_pure S ends girth ctx.tree.source (idx.inside _ (hi.le.trans sel.extent_le))
      exterior pure edge.symm (legs.route.inside _ on) near
  rcases key with ⟨z,on,base,near⟩ | ⟨e,anchor,which⟩
  · have lim := List.idxOf_lt_length_of_mem on
    have bound : (N).idxOf z≤(I).length := by change _ ≤ mid.length+1; simp at lim; omega
    have small := sel.base_before bound shape base
    change pos sel z<k at small
    rw [unique z on near,posI] at small
    omega
  · obtain ⟨on,nb⟩ := armOwner_spec visible
    have here : sel.rank (armPosition G N a)=i := (congrArg (pos sel) (unique _ on nb)).trans posI
    have endpoints := sel.anchor_bounds shape anchor
    change (sel.rank (min (armPosition G N e.1) (armPosition G N e.2))=k ∧
      sel.rank (max (armPosition G N e.1) (armPosition G N e.2))=l) ∨
      (sel.rank (min (armPosition G N e.1) (armPosition G N e.2))=l ∧
      sel.rank (max (armPosition G N e.1) (armPosition G N e.2))=k) at endpoints
    rcases le_total (armPosition G N e.1) (armPosition G N e.2) with o | o
    · rw [min_eq_left o,max_eq_right o] at endpoints
      rcases which with rfl | rfl <;> omega
    · rw [min_eq_right o,max_eq_left o] at endpoints
      rcases which with rfl | rfl <;> omega

theorem between_palette {n : ℕ} (failure : CoreFailure n G) (S : Stmt.ObstructionTheorem) (ends : ShortAfterErase)
    {k l i : ℕ} (shape : sel.range=.truncation k l) (before : k < i) (after : i<l)
    {xs : List ℕ} {last : ℕ} (Y : ColourChange) (f : ℕ → Colour) :
    ∃ c, ∀ g : ℕ → Colour, (∀ z, z ∉ C.openVariables → g z=Y.labels (f z)) →
      (Y.word (C.word (zone sel) ctx.oriented xs last)).palette g (v i)=row (!(Y.sign (RouteIndex.bond G v i))) c := by
  have length := sel.truncation_extent shape
  have lo : 0 < i := by omega
  have hi : i<sel.extent := by omega
  obtain ⟨a,here⟩ := interior_star sel ctx lo hi
  obtain ⟨on,aOut,p,q,star,inP,inQ⟩ := here
  have kept := retained_between ctx failure S ends shape before after star.nb₃.symm
  have closed : a ∉ C.openVariables := fun h => kept (mem_sdiff.1 h).1
  have free : a ∉ C.arms := by
    intro hit
    obtain ⟨mark,hm,rfl⟩ := mem_image.1 hit
    exact (mem_union.1 (C.occurrence ctx.oriented hm).2.1).elim aOut kept
  refine ⟨Y.labels (f a),?_⟩
  intro g agree
  rw [C.changed_inner (zone sel) ctx.oriented Y f g agree ⟨on,aOut,p,q,star,inP,inQ⟩]
  simp only [MoveFamily.Choices.changedContact,ite_eq_right free,agree _ closed,
    (internal_signs sel ctx lo hi star.nb₃.symm).1,Y.sign_not]

end Seven.LegCut
