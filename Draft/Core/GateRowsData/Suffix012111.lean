module

public import Draft.Core.GateRowsData.Suffix012111Slot0
public import Draft.Core.GateRowsData.Suffix012111Slot1
public import Draft.Core.GateRowsData.Suffix012111Slot2
public import Draft.Core.GateRowsData.Suffix012111Slot3
public import Draft.Core.GateRowsData.Suffix012111Slot4

@[expose] public section

/-! # Port kinds and stored tables for the full exterior suffix -/

namespace Seven.GateBits.Suffix012111

def tables : List (Array Nat) := [Suffix012111Slot0.table, Suffix012111Slot1.table, Suffix012111Slot2.table, Suffix012111Slot3.table, Suffix012111Slot4.table]

theorem fits : KindColumns [2, 49, 14, 14, 14] 0 0 [.mark, .run, .mark, .mark, .mark] tables :=
  KindColumns.cons Suffix012111Slot0.fits (KindColumns.cons Suffix012111Slot1.fits (KindColumns.cons Suffix012111Slot2.fits (KindColumns.cons Suffix012111Slot3.fits (KindColumns.cons Suffix012111Slot4.fits (KindColumns.nil 5 5)))))

end Seven.GateBits.Suffix012111
