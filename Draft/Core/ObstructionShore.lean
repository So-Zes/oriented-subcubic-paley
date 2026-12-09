module

public import Draft.Core.ObstructionCompletion
public import Draft.Core.PinGeometry

@[expose] public section

/-!
# An unused internal arc isolates an obstruction shore

Subdividing that arc makes both of its incidences cross the shore of the
old obstruction. The two-edge attachment bound leaves no room for another
crossing edge. The entire induced subgraph is then the old obstruction
together with its one extra arc.
-/

namespace Seven.Completion

open Finset

variable {S H : ArcPin.ArcSet}

theorem isolated_by_extra (bound : ObstructionAttachment) (bad : Obstruction S)
    (sub : S ⊆ H) (o : Oriented H) (d : Subcubic H) {a b : ℕ} (edge : (a,b) ∈ H)
    (missing : (a,b) ∉ S) (aS : a ∈ supp S) (bS : b ∈ supp S) : cut H (supp S) = ∅ := by
  obtain ⟨z,fresh⟩ := exists_fresh (supp H)
  let p : ArcPin := ⟨a,b,z,true,false,o.ne_of_nb (Or.inl edge)⟩
  have used : p.old ∈ H := edge
  have outside : z ∉ supp S := fun h => fresh (supp_mono sub h)
  have kept : H.erase (a,b) ⊆ p.expand H := by
    rw [ArcPin.expand,ite_eq_left used]
    exact subset_union_left
  have parts : p.arcs ⊆ p.expand H := by
    rw [ArcPin.expand,ite_eq_left used]
    exact subset_union_right
  have retained : S ⊆ p.expand H :=
    (subset_erase.2 ⟨sub,missing⟩).trans kept
  let C := cut (p.expand H) (supp S)
  have az : (a,z) ∈ C := mem_cut.2 ⟨parts (mem_insert_self ..),fun same => outside (same.1 aS)⟩
  have zb : (z,b) ∈ C :=
    mem_cut.2 ⟨parts (mem_insert_of_mem (mem_singleton_self _)),fun same => outside (same.2 bS)⟩
  have limit : C.card ≤ 2 := bound _ _ bad retained (p.subcubic_expand fresh d) (p.oriented_expand fresh o)
  apply eq_empty_iff_forall_notMem.2
  intro e member
  obtain ⟨old,cross⟩ := mem_cut.1 member
  have ne : e ≠ (a,b) := by
    rintro rfl
    exact cross (iff_of_true aS bS)
  have current : e ∈ C := mem_cut.2 ⟨kept (mem_erase.2 ⟨ne,old⟩),cross⟩
  have first : e ≠ (a,z) := by
    rintro rfl
    exact fresh (snd_mem_supp old)
  have second : e ≠ (z,b) := by
    rintro rfl
    exact fresh (fst_mem_supp old)
  have distinct : (a,z) ≠ (z,b) := fun eq => outside ((Prod.mk.inj eq).1 ▸ aS)
  exact (not_lt_of_ge limit) (two_lt_card.2 ⟨e,current,(a,z),az,(z,b),zb,first,second,distinct⟩)

/-- Every arc among the vertices of an obstruction already belongs to the
obstruction, except possibly for one arc. In the latter case the support
has no crossing edge anywhere in H. -/
theorem inside_shore (bound : ObstructionAttachment) (bad : Obstruction S)
    (sub : S ⊆ H) (o : Oriented H) (d : Subcubic H) :
    inside H (supp S) = S ∨ ∃ e, e ∉ S ∧ inside H (supp S) = insert e S ∧ cut H (supp S) = ∅ := by
  have old : S ⊆ inside H (supp S) := fun _ he => mem_inside.2 ⟨sub he,fst_mem_supp he,snd_mem_supp he⟩
  have spans : supp S = supp (inside H (supp S)) :=
    Subset.antisymm (supp_mono old) (supp_inside.trans inter_subset_right)
  rcases spanning_completion bound bad old spans (o.mono inside_subset) (d.mono inside_subset) with eq |
      ⟨e,absent,eq⟩
  · exact Or.inl eq
  · have here : e ∈ inside H (supp S) := eq.symm ▸ mem_insert_self ..
    obtain ⟨present,left,right⟩ := mem_inside.1 here
    exact Or.inr ⟨e,absent,eq,isolated_by_extra bound bad sub o d present absent left right⟩

end Seven.Completion
