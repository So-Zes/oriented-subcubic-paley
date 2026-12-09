module

public import Draft.Core.CriticalObstructions
public import Draft.Core.ObstructionShore

@[expose] public section

/-!
# A second obstruction crossing a shore

Each proper shore of an obstruction has at least two crossing arcs. If the
shore is itself the support of another obstruction, those two arcs exhaust the
attachment cut, and the first obstruction is induced on its support.
-/

namespace Seven

open Finset

variable {S T H : ArcPin.ArcSet} {X : Finset ℕ} {a b : ℕ}

theorem Obstruction.maps_cut_del (bad : Obstruction T) (aT : a ∈ supp T) (aX : a ∈ X) :
    Maps (del T X) := by
  apply bad.maps_proper
  refine lt_of_le_of_ne del_subset fun eq => ?_
  exact not_mem_supp_del aX (eq.symm ▸ aT)

theorem Obstruction.maps_cut_inside (bad : Obstruction T) (bT : b ∈ supp T) (bX : b ∉ X) :
    Maps (inside T X) := by
  apply bad.maps_proper
  refine lt_of_le_of_ne inside_subset fun eq => ?_
  exact bX ((supp_inside.trans inter_subset_right) (eq.symm ▸ bT))

theorem Obstruction.cut_at_least_two (bad : Obstruction T) (noMap : Stmt.ObstructionNoMap)
    (aT : a ∈ supp T) (aX : a ∈ X) (bT : b ∈ supp T) (bX : b ∉ X) : 2 ≤ (cut T X).card := by
  by_contra! small
  exact noMap T bad (maps_of_bridge (bad.maps_cut_inside bT bX) (bad.maps_cut_del aT aX) (by omega))

theorem Obstruction.degree_at_least_two (bad : Obstruction T) (noMap : Stmt.ObstructionNoMap)
    (o : Oriented T) (aT : a ∈ supp T) : 2 ≤ deg T a := by
  obtain ⟨b,nb⟩ := mem_supp.1 aT
  have outside : b ∉ ({a} : Finset ℕ) := by simpa using (o.ne_of_nb nb).symm
  have k := bad.cut_at_least_two noMap aT (mem_singleton_self a) nb.right_mem outside
  rwa [cut_singleton o] at k

theorem Obstruction.crossing_cut (bound : ObstructionAttachment) (noMap : Stmt.ObstructionNoMap)
    (first : Obstruction S) (second : Obstruction T) (sH : S ⊆ H) (tH : T ⊆ H)
    (o : Oriented H) (d : Subcubic H) (aT : a ∈ supp T) (aS : a ∈ supp S)
    (bT : b ∈ supp T) (bS : b ∉ supp S) :
    (cut T (supp S)).card = 2 ∧ cut T (supp S) = cut H (supp S) ∧
    inside H (supp S) = S ∧ inside T (supp S) ⊆ S := by
  have lower := second.cut_at_least_two noMap aT aS bT bS
  have upper := bound S H first sH d o
  have subset : cut T (supp S) ⊆ cut H (supp S) := fun _ he =>
    mem_cut.2 ⟨tH (mem_cut.1 he).1,(mem_cut.1 he).2⟩
  have le := card_le_card subset
  have card : (cut T (supp S)).card = 2 := by omega
  have eq := eq_of_subset_of_card_le subset (by omega)
  have induced : inside H (supp S) = S := by
    rcases Completion.inside_shore bound first sH o d with old | ⟨_,_,_,empty⟩
    · exact old
    · rw [eq,empty,card_empty] at card
      contradiction
  refine ⟨card,eq,induced,?_⟩
  intro e he
  obtain ⟨edge,left,right⟩ := mem_inside.1 he
  exact induced ▸ (mem_inside.2 ⟨tH edge,left,right⟩ : e ∈ inside H (supp S))

end Seven
