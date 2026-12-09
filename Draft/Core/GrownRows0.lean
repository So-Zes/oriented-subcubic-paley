module

public import Draft.Core.SecondaryRows0A
public import Draft.Core.SecondaryRows0B
public import Draft.Core.SecondaryPhysical

@[expose] public section

/-! Both halves of the physical secondary strategy table. -/

namespace Seven.SquareGrow

def rows0 : List Row := (Samples.rows0A ++ Samples.rows0B).map Samples.Entry.row

theorem valid0 (r : Row) (mem : r ∈ rows0) : r.valid = true :=
  Samples.of_halves (left:=Samples.rows0A) (right:=Samples.rows0B) Samples.valid0A Samples.valid0B mem

end Seven.SquareGrow
