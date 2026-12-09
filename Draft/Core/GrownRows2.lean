module

public import Draft.Core.SecondaryRows2A
public import Draft.Core.SecondaryRows2B
public import Draft.Core.SecondaryPhysical

@[expose] public section

/-! Both halves of the physical secondary strategy table. -/

namespace Seven.SquareGrow

def rows2 : List Row := (Samples.rows2A ++ Samples.rows2B).map Samples.Entry.row

theorem valid2 (r : Row) (mem : r ∈ rows2) : r.valid = true :=
  Samples.of_halves (left:=Samples.rows2A) (right:=Samples.rows2B) Samples.valid2A Samples.valid2B mem

end Seven.SquareGrow
