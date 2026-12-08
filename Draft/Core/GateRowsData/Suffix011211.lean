import Draft.Core.GateRowsData.Suffix011211Slot0
import Draft.Core.GateRowsData.Suffix011211Slot1
import Draft.Core.GateRowsData.Suffix011211Slot2
import Draft.Core.GateRowsData.Suffix011211Slot3
import Draft.Core.GateRowsData.Suffix011211Slot4

/-! # Port kinds and stored tables for the full exterior suffix -/

namespace Seven.GateBits.Suffix011211

def tables : List (Array Nat) := [Suffix011211Slot0.table, Suffix011211Slot1.table, Suffix011211Slot2.table, Suffix011211Slot3.table, Suffix011211Slot4.table]

theorem fits : KindColumns [2, 14, 49, 14, 14] 0 0 [.mark, .mark, .run, .mark, .mark] tables :=
  KindColumns.cons Suffix011211Slot0.fits (KindColumns.cons Suffix011211Slot1.fits (KindColumns.cons Suffix011211Slot2.fits (KindColumns.cons Suffix011211Slot3.fits (KindColumns.cons Suffix011211Slot4.fits (KindColumns.nil 5 5)))))

end Seven.GateBits.Suffix011211
