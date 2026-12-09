module

public import Draft.Core.OneOpenPath
public import Draft.Core.FullOpenCases

@[expose] public section

/-! # The marked companion of a single open arm at a leaf -/

namespace Seven.RunIndex.Selection

theorem Entire.before {ι : Type*} {P : RunIndex ι} {s : P.Selection} (full : s.Entire) (i : ℕ) :
    s.range.BeforeRun i := by
  cases kind : s.range with
  | fullPath | fork => trivial
  | truncation k l => exact False.elim (full k l kind)

end Seven.RunIndex.Selection

namespace Seven.LegCut

open Finset PathWord InducedClusters MoveFamily.Choices

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph)
    (same : SameSupport T.family.graph) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "v" => atIndex sel
local notation "V" => sites sel

def WithMark (G : ArcPin.ArcSet) (sites' marks : Finset ℕ) (x i a : ℕ) := ∃ b, Star G x i a b ∧
  x ∈ sites' ∧ i ∈ sites' ∧ a ∉ sites' ∧ b ∉ sites' ∧ b ∈ marks

theorem single_end_mark (ok : (reduction T ctx d clean hK oH dH same).Admissible ps)
    {x i a : ℕ} (whereAt : pos sel x=0 ∨ pos sel x=sel.extent) (room : sel.range.BeforeRun (pos sel x))
    (on : x ∈ V) (path : i ∈ V) (starred : ∃ p q, Star G x i p q ∧ p ∉ V ∧ q ∉ V)
    (active : a ∈ C.openVariables) (edge : Nb G a x) (only : ∀ z ∈ C.openVariables, Nb G z x → z=a) :
    WithMark G V C.arms x i a := by
  obtain ⟨p,q,star,offP,offQ⟩ := starred
  have offA : a ∉ V := fun hv => (zone sel).outside _ (mem_sdiff.1 active).1 ((zone sel).sites hv)
  have getMark {b : ℕ} (S : Star G x i a b) (out : b ∉ V) : b ∈ C.arms := by
    by_contra free
    have dull : b ∉ C.openVariables := fun h => S.bc (only b h S.nb₃.symm).symm
    rcases unmarked_in_segment T ctx C on S.nb₃ out free dull room with ⟨pin,hp,rfl⟩ | branch
    · have middle := sel.allowed_interior (pinned_range T ctx d clean hK oH dH same ok hp on S.nb₃.symm)
      omega
    · have ⟨_,lo,hi,_⟩ := fork_indices (branch_in_segment room branch)
      omega
  rcases (star.nb a).1 edge.symm with rfl | rfl | rfl
  · exact False.elim (offA path)
  · exact ⟨q,star,on,path,offP,offQ,getMark star offQ⟩
  · exact ⟨p,star.swap,on,path,offQ,offP,getMark star.swap offP⟩

theorem single_end_palette {xs : List ℕ} {last x i a : ℕ} (Y : ColourChange) (f : ℕ → Colour)
    (required : QMap C.conditions f) (active : a ∈ C.openVariables) (here : WithMark G V C.arms x i a) :
    ∃ M : Colours, M.card=5 ∧ ∀ g : ℕ → Colour, (∀ z, z ∉ C.openVariables → g z=Y.labels (f z)) →
      (Y.word (C.word (zone sel) ctx.oriented xs last)).palette g x=row (Y.sign (dir G a x)) (g a) ∩ M := by
  obtain ⟨b,S,on,path,offA,offB,marked⟩ := here
  let M := ((C.marked (zone sel) ctx.oriented).palette f b).map Y.labels.toEmbedding
  have size : M.card=5 := (card_map _).trans (C.mark_five (zone sel) ctx.oriented required marked)
  have open' : a ∉ C.arms := fun ha => (mem_sdiff.1 active).2 (mem_union_left _ ha)
  refine ⟨M,size,?_⟩
  intro g agree
  rw [C.changed_leaf (zone sel) ctx.oriented Y f g agree on S path offA offB]
  simp only [MoveFamily.Choices.changedContact,ite_eq_left marked,ite_eq_right open',M]

include ctx in
theorem mixed_final_bond {a : ℕ} (mixed : ¬ Pure G (v sel.extent))
    (here : WithMark G V C.arms (v sel.extent) (v (sel.extent-1)) a) :
    RouteIndex.bond G v (sel.extent-1)=!(dir G a (v sel.extent)) := by
  obtain ⟨b,S,_,_,aOff,bOff,_⟩ := here
  have size := extent_pos sel
  unfold RouteIndex.bond
  rw [show sel.extent-1+1=sel.extent by omega]
  have arms := (endpoint_types (sel:=sel) ctx size aOff bOff).2 S.nb₂.symm S.nb₃.symm
  have fromB := (sarc_dir S.nb₃.symm).symm
  rw [←arms] at fromB
  have different : dir G (v (sel.extent-1)) (v sel.extent)≠dir G a (v sel.extent) := by
    intro eq
    have fromPath := (sarc_dir S.nb₁.symm).symm
    rw [eq] at fromPath
    exact mixed (S.pure_iff.2 ⟨_,fromPath,(sarc_dir S.nb₂.symm).symm,fromB⟩)
  exact Bool.eq_not_of_ne different

end Seven.LegCut
