module

public import Draft.Core.SquareMasks
public import Draft.Core.SquareMaskValues

@[expose] public section

/-! Identifying the computed four-port square mask with its physical edges. -/

namespace Seven.SquareValues

private theorem near_eq : ∀ s x, near s x=SquareMasks.near s x := by decide +kernel

private theorem edge_eq (o : Nat) (i : Fin 4) (x : Fin 7) : edge o i x=SquareMasks.spoke o i x := by
  change spoke (o.testBit (4+i.val)) i x =
    Slice.dig [1,7,7,7] i.val (SquareMasks.near (o.testBit (4+i.val)) x)
  exact (spoke_eq _ _ _).trans (congrArg (Slice.dig [1,7,7,7] i.val) (near_eq _ _))

private theorem fixed_eq (o i : Nat) (x y : Fin 7) : fixed o i x y = SquareMasks.fixed o i x y := by
  simp only [fixed,SquareMasks.fixed,near_eq]

private theorem any7_eq (f : Fin 7 → Nat) : any7 f=SquareMasks.any7 f := rfl

theorem mask_eq (o : Nat) : mask o=SquareMasks.squareMask o := by
  simp only [mask,SquareMasks.squareMask,any7_eq,edge_eq,fixed_eq,SquareMasks.guarded]

theorem lookup_eq (o : Fin 256) : Bounded.PrimarySquare.lookup o=SquareMasks.squareMask o.val :=
  (checked o).symm.trans (mask_eq o.val)

end Seven.SquareValues
