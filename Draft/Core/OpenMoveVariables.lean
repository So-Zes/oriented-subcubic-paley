module

public import Draft.Core.OpenOwners

@[expose] public section

/-! # The shared and paired variables of a physical move family -/

namespace Seven.MoveFamily.Choices

open Finset

variable {G : ArcPin.ArcSet} {K V A : Finset ℕ} {T : MoveCatalog G K V A} {ps : List ArcPin} (C : T.family.Choices ps)

noncomputable def openRuns := T.family.moves.filter fun m => m.first≠m.last ∧ C.mode m=none

noncomputable def sharedVariables := C.openVariables \ (C.openRuns.biUnion LegMove.arms)

theorem open_partition : C.openVariables=C.sharedVariables ∪ C.openRuns.biUnion LegMove.arms := by
  classical
  have within : C.openRuns.biUnion LegMove.arms ⊆ C.openVariables := by
    intro a ha
    obtain ⟨m,hm,inM⟩ := mem_biUnion.1 ha
    obtain ⟨member,pair,free⟩ := mem_filter.1 hm
    exact C.unconverted T member pair free inM
  exact (sdiff_union_of_subset within).symm

theorem shared_sites (Z : ArmZone G K V A) {a : ℕ} (ha : a ∈ C.sharedVariables) :
    ∃ x ∈ V, ∃ y ∈ V, x≠y ∧ Nb G a x ∧ Nb G a y := by
  obtain ⟨live,away⟩ := mem_sdiff.1 ha
  rcases C.open_shape T Z live with ⟨m,hm,free,pair,inM⟩ | shared
  · exact False.elim (away (mem_biUnion.2 ⟨m,mem_filter.2 ⟨hm,pair,free⟩,inM⟩))
  · exact shared

end Seven.MoveFamily.Choices
