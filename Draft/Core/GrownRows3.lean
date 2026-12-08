import Draft.Core.SecondaryRows3A
import Draft.Core.SecondaryRows3B
import Draft.Core.SecondaryPhysical

/-! Both halves of the physical secondary strategy table. -/

namespace Seven.SquareGrow

def rows3 : List Row := (Samples.rows3A ++ Samples.rows3B).map Samples.Entry.row

theorem valid3 (r : Row) (mem : r ∈ rows3) : r.valid = true :=
  Samples.of_halves (left:=Samples.rows3A) (right:=Samples.rows3B) Samples.valid3A Samples.valid3B mem

end Seven.SquareGrow
