module

public import Draft.Core.OpenMoveVariables
public import Draft.Core.ChoicePalettes

@[expose] public section

/-! # Transporting a choice of pins and its word data across equal deletion sets -/

namespace Seven.MoveCatalog

open Finset PathWord

variable {G : ArcPin.ArcSet} {K V A V' A' : Finset ℕ} (T : MoveCatalog G K V A)
    {ps : List ArcPin} (C : T.family.Choices ps)

theorem reindexed (sites : V'=V) (arms : A'=A) (Z : ArmZone G K V A) (Z' : ArmZone G K V' A') (o : Oriented G) :
    ∃ (T' : MoveCatalog G K V' A') (C' : T'.family.Choices ps),
      T'.family.moves=T.family.moves ∧ T'.family.graph=T.family.graph ∧ C'.conditions=C.conditions ∧
      C'.openRuns=C.openRuns ∧ C'.openVariables=C.openVariables ∧ C'.sharedVariables=C.sharedVariables ∧
      ∀ (xs ys : List ℕ) (last start : ℕ),
        (C'.word Z' o ys start).contacts=(C.word Z o xs last).contacts ∧
        (C'.word Z' o ys start).links=(C.word Z o xs last).links := by
  cases sites
  cases arms
  exact ⟨T,C,rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ _ _ => ⟨rfl,rfl⟩⟩

end Seven.MoveCatalog

namespace Seven.MoveFamily.Choices

open Finset PathWord

variable {G : ArcPin.ArcSet} {K V A : Finset ℕ} {T : MoveCatalog G K V A} {ps : List ArcPin}
    (C : T.family.Choices ps) (zone : ArmZone G K V A) (o : Oriented G) {xs : List ℕ} {last : ℕ}

theorem palette_local {g h : ℕ → Colour} {E : Finset ℕ}
    (inside : E ⊆ C.openVariables) (equal : ∀ z, z ∉ E → g z=h z) {x : ℕ} (on : x ∈ V)
    (clear : ∀ a ∈ E, ¬Nb G a x) :
    (C.word zone o xs last).palette g x=(C.word zone o xs last).palette h x := by
  let M := C.marked zone o
  have agreement (a : ℕ) (ha : a ∉ C.openVariables) : g a=h a := equal _ (fun he => ha (inside he))
  have localEq (a : ℕ) (touch : Nb G a x) : M.contact g x a=M.contact h x a := by
    by_cases arm : a ∈ C.arms
    · rw [MarkedArms.contact,MarkedArms.contact,ite_eq_left arm,ite_eq_left arm]
      exact C.open_unchanged zone o agreement arm
    · simp only [MarkedArms.contact,ite_eq_right arm,equal a (fun he => clear a he touch)]
  ext col
  change col ∈ (M.physicalWord _ _ _ _).palette g x ↔ col ∈ (M.physicalWord _ _ _ _).palette h x
  rw [M.palette_neighbours _ _ _ _ o g on,M.palette_neighbours _ _ _ _ o h on]
  exact ⟨fun seen a off edge => localEq a edge ▸ seen a off edge,
    fun seen a off edge => (localEq a edge).symm ▸ seen a off edge⟩

end Seven.MoveFamily.Choices
