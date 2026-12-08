import Draft.Core.GateRowsData.Suffix22121Slot0
import Draft.Core.GateRowsData.Suffix22121Slot1
import Draft.Core.GateRowsData.Suffix22121Slot2
import Draft.Core.GateRowsData.Suffix22121Slot3

/-! # Port kinds and stored tables for the full exterior suffix -/

namespace Seven.GateBits.Suffix22121

def tables : List (Array Nat) := [Suffix22121Slot0.table, Suffix22121Slot1.table, Suffix22121Slot2.table, Suffix22121Slot3.table]

theorem fits : KindColumns [49, 14, 49, 14] 2 0 [.run, .mark, .run, .mark] tables :=
  KindColumns.cons Suffix22121Slot0.fits (KindColumns.cons Suffix22121Slot1.fits (KindColumns.cons Suffix22121Slot2.fits (KindColumns.cons Suffix22121Slot3.fits (KindColumns.nil 6 4))))

end Seven.GateBits.Suffix22121
