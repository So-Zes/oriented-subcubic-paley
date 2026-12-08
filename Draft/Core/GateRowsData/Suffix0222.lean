import Draft.Core.GateRowsData.Suffix0222Slot0
import Draft.Core.GateRowsData.Suffix0222Slot1
import Draft.Core.GateRowsData.Suffix0222Slot2

/-! # Port kinds and stored tables for the full exterior suffix -/

namespace Seven.GateBits.Suffix0222

def tables : List (Array Nat) := [Suffix0222Slot0.table, Suffix0222Slot1.table, Suffix0222Slot2.table]

theorem fits : KindColumns [7, 49, 49] 0 0 [.run, .run, .run] tables :=
  KindColumns.cons Suffix0222Slot0.fits (KindColumns.cons Suffix0222Slot1.fits (KindColumns.cons Suffix0222Slot2.fits (KindColumns.nil 3 3)))

end Seven.GateBits.Suffix0222
