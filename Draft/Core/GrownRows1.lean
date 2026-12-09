module

public import Draft.Core.SecondaryRows1A
public import Draft.Core.SecondaryRows1B
public import Draft.Core.SecondaryPhysical

@[expose] public section

/-! Both halves of the physical secondary strategy table. -/

namespace Seven.SquareGrow

def rows1 : List Row := (Samples.rows1A ++ Samples.rows1B).map Samples.Entry.row

theorem valid1 (r : Row) (mem : r ∈ rows1) : r.valid = true :=
  Samples.of_halves (left:=Samples.rows1A) (right:=Samples.rows1B) Samples.valid1A Samples.valid1B mem

end Seven.SquareGrow
