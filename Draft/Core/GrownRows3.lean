module

public import Draft.Core.SecondaryRows3A
public import Draft.Core.SecondaryRows3B
public import Draft.Core.SecondaryPhysical

@[expose] public section

/-! Both halves of the physical secondary strategy table. -/

namespace Seven.SquareGrow

def rows3 : List Row := (Samples.rows3A ++ Samples.rows3B).map Samples.Entry.row

theorem valid3 (r : Row) (mem : r ∈ rows3) : r.valid = true :=
  Samples.of_halves (left:=Samples.rows3A) (right:=Samples.rows3B) Samples.valid3A Samples.valid3B mem

end Seven.SquareGrow
