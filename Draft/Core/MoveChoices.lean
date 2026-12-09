module

public import Draft.Core.MoveContacts
public import Draft.Core.PinFormula
public import Draft.Core.TreePins

@[expose] public section

/-!
# Reading the physical mode of every move from the selected pins

Only the fibres of selected shore arcs need to consist of a single move.
The other moves may still have parallel images. Every unconverted shore
arc survives, and both signed arcs of every selected move occur in the
physical pinned graph.
-/

namespace Seven.MoveFamily

open Finset

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} (F : MoveFamily G K X)

structure Choices (ps : List ArcPin) where
  mode : LegMove → Option Bool
  selected : ∀ m ∈ F.moves, ∀ s, mode m = some s → m.pin s ∈ ps
  all : ∀ p ∈ ps, ∃ m ∈ F.moves, ∃ s, mode m = some s ∧ m.pin s = p
  unique : ∀ p ∈ ps, ∀ m ∈ F.moves, ∀ n ∈ F.moves, m.old = p.old → n.old = p.old → m = n
  independent : ps.Pairwise ArcPin.Independent

private theorem same_pin {ps : List ArcPin} {p q : ArcPin} (ind : ps.Pairwise ArcPin.Independent)
    (hp : p ∈ ps) (hq : q ∈ ps) (same : p.old = q.old) : p = q := by
  induction ps with
  | nil => exact (List.not_mem_nil hp).elim
  | cons x xs ih =>
    obtain ⟨apart,tail⟩ := List.pairwise_cons.1 ind
    rcases List.mem_cons.1 hp with rfl | a <;> rcases List.mem_cons.1 hq with rfl | b
    · rfl
    · exact ((apart q b).old same).elim
    · exact ((apart p a).old same.symm).elim
    · exact ih tail a b

noncomputable def choices {ps : List ArcPin} (ind : ps.Pairwise ArcPin.Independent)
    (actual : ∀ p ∈ ps, ∃ m ∈ F.moves, ∃ s, m.pin s = p)
    (unique : ∀ p ∈ ps, ∀ m ∈ F.moves, ∀ n ∈ F.moves, m.old = p.old → n.old = p.old → m = n) : F.Choices ps := by
  classical
  let mode (m : LegMove) := if h : ∃ s, m.pin s ∈ ps then some (Classical.choose h) else none
  have hit (m : LegMove) (s : Bool) (h : mode m = some s) : m.pin s ∈ ps := by
    by_cases live : ∃ t, m.pin t ∈ ps
    · have eq : Classical.choose live = s := Option.some.inj (by simpa only [mode,dite_eq_left live] using h)
      exact eq ▸ Classical.choose_spec live
    · have absent : mode m = none := dite_eq_right live
      rw [absent] at h
      contradiction
  refine ⟨mode,fun m _ s h => hit m s h,?_,unique,ind⟩
  intro p hp
  obtain ⟨m,hm,s,rfl⟩ := actual p hp
  have live : ∃ t, m.pin t ∈ ps := ⟨s,hp⟩
  have eq : mode m = some (Classical.choose live) := by simp only [mode,dite_eq_left live]
  exact ⟨m,hm,_,eq,same_pin ind (hit m _ eq) hp (by simp)⟩

namespace Choices

variable {F} {ps : List ArcPin} (C : F.Choices ps)

include C in
theorem keys (p : ArcPin) (hp : p ∈ ps) : p.old ∈ F.graph := by
  obtain ⟨m,hm,s,_,rfl⟩ := C.all p hp
  exact (m.pin_old s).symm ▸ mem_union_right _ (mem_image_of_mem LegMove.old hm)

theorem retained {m : LegMove} (hm : m ∈ F.moves) :
    m.shore (C.mode m) ⊆ ArcPin.expandAll ps F.graph := by
  rw [ArcPin.expandAll_eq ps C.independent C.keys]
  cases h : C.mode m with
  | none =>
    apply singleton_subset_iff.2 (mem_union_left _ (mem_sdiff.2 ⟨mem_union_right _
      (mem_image_of_mem LegMove.old hm), ?_⟩))
    intro old
    obtain ⟨p,hp,eq⟩ := ArcPin.mem_oldArcs.1 old
    obtain ⟨t,ht,s,chosen,password⟩ := C.all p hp
    have same := C.unique p hp m hm t ht eq.symm ((t.pin_old s).symm.trans (congrArg ArcPin.old password))
    rw [same,chosen] at h
    contradiction
  | some s =>
    exact fun _ hleg => mem_union_right _ (ArcPin.mem_newArcs.2 ⟨m.pin s,C.selected _ hm s h,hleg⟩)

def middles (ps : List ArcPin) : Finset ℕ := ps.toFinset.image ArcPin.middle

include C in
theorem support : supp (ArcPin.expandAll ps F.graph) ⊆ supp F.graph ∪ middles ps := by
  have fresh (p : ArcPin) (hp : p ∈ ps) : p.middle ∉ supp F.graph := by
    obtain ⟨m,hm,s,_,rfl⟩ := C.all p hp
    exact (F.pin_sites hm s).2.2
  exact ArcPin.support_all_within ps (ArcPin.fresh_of_independent ps C.independent fresh) subset_union_left
    (fun p hp => mem_union_right _ (mem_image_of_mem _ (List.mem_toFinset.2 hp)))

end Choices
end Seven.MoveFamily
