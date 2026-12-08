import Draft.Core.GateRowsData.Suffix21121Slot0
import Draft.Core.GateRowsData.Suffix21121Slot1
import Draft.Core.GateRowsData.Suffix21121Slot2
import Draft.Core.GateRowsData.Suffix21121Slot3

/-! # Port kinds and stored tables for the full exterior suffix -/

namespace Seven.GateBits.Suffix21121

def tables : List (Array Nat) := [Suffix21121Slot0.table, Suffix21121Slot1.table, Suffix21121Slot2.table, Suffix21121Slot3.table]

theorem fits : KindColumns [14, 14, 49, 14] 2 0 [.mark, .mark, .run, .mark] tables :=
  KindColumns.cons Suffix21121Slot0.fits (KindColumns.cons Suffix21121Slot1.fits (KindColumns.cons Suffix21121Slot2.fits (KindColumns.cons Suffix21121Slot3.fits (KindColumns.nil 6 4))))

end Seven.GateBits.Suffix21121
