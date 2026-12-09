module

public import Draft.Core.GatePackedExceptions

@[expose] public section

/-! # Binary products in the printed boundary lists -/

namespace Seven.GateSheet.ExceptionBlocks

/-- Fold the printed leaves in their original left-associative order. The abstract operation
lets a concrete row identify its syntax before any 60-word list is expanded. -/
def form {α : Type} (p : ExceptionBlocks) (block : Nat → Nat → Nat → α) (combine : α → α → α) : α :=
  match p.main.toList with
  | [] => block p.bits p.tail p.last
  | z :: zs =>
    (zs.map (block p.bits 60) ++ [block p.bits p.tail p.last]).foldl combine (block p.bits 60 z)

theorem form_words (p : ExceptionBlocks) : p.form GateBits.wordBlock (·++·)=p.words := by
  unfold form words
  cases p.main.toList <;> rfl

end Seven.GateSheet.ExceptionBlocks
