module

public import Draft.Core.NormalizedLetters
public import Draft.Core.SpanningFrame

@[expose] public section

/-! # The four private arm vertices of two spanning runs -/

namespace Seven.LegCut

open Finset PathWord

variable {G : ArcPin.ArcSet} {K V A : Finset ℕ} {T : MoveCatalog G K V A} {ps : List ArcPin}
    (C : T.family.Choices ps) (zone : ArmZone G K V A) (ctx : TreeContext G K)

theorem pair_end_palette {xs : List ℕ} {last x i a b : ℕ} (Y : ColourChange) (f : ℕ → Colour)
    (active : a ∈ C.openVariables) (other : b ∈ C.openVariables) (xOn : x ∈ V) (iOn : i ∈ V)
    (xi : Nb G x i) (xa : Nb G x a) (xb : Nb G x b) (diff : a≠b)
    (g : ℕ → Colour) (agree : ∀ z, z ∉ C.openVariables → g z=Y.labels (f z)) :
    (Y.word (C.word zone ctx.oriented xs last)).palette g x=
      row (Y.sign (dir G a x)) (g a) ∩ row (Y.sign (dir G b x)) (g b) := by
  have off {w : ℕ} (hw : w ∈ C.openVariables) : w ∉ V := fun hv => zone.outside _ (mem_sdiff.1 hw).1 (zone.sites hv)
  have unmarked {w : ℕ} (hw : w ∈ C.openVariables) : w ∉ C.arms := fun hv => (mem_sdiff.1 hw).2 (mem_union_left _ hv)
  obtain ⟨z,S⟩ := exists_star₂ ctx.oriented (ctx.cubic _ xi.left_mem) xa xb diff
  rcases (S.nb i).1 xi with ai | bi | rfl
  · exact False.elim (off active (ai ▸ iOn))
  · exact False.elim (off other (bi ▸ iOn))
  · rw [C.changed_leaf zone ctx.oriented Y f g agree xOn S.rot.rot iOn (off active) (off other)]
    simp only [MoveFamily.Choices.changedContact,ite_eq_right (unmarked active),ite_eq_right (unmarked other)]

end Seven.LegCut
