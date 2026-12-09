module

public import Draft.Core.GateRowsData.Suffix011112Slot0
public import Draft.Core.GateRowsData.Suffix011112Slot1
public import Draft.Core.GateRowsData.Suffix011112Slot2
public import Draft.Core.GateRowsData.Suffix011112Slot3
public import Draft.Core.GateRowsData.Suffix011112Slot4

@[expose] public section

/-! # Port kinds and stored tables for the full exterior suffix -/

namespace Seven.GateBits.Suffix011112

def tables : List (Array Nat) := [Suffix011112Slot0.table, Suffix011112Slot1.table, Suffix011112Slot2.table, Suffix011112Slot3.table, Suffix011112Slot4.table]

theorem fits : KindColumns [2, 14, 14, 14, 49] 0 0 [.mark, .mark, .mark, .mark, .run] tables :=
  KindColumns.cons Suffix011112Slot0.fits (KindColumns.cons Suffix011112Slot1.fits (KindColumns.cons Suffix011112Slot2.fits (KindColumns.cons Suffix011112Slot3.fits (KindColumns.cons Suffix011112Slot4.fits (KindColumns.nil 5 5)))))

end Seven.GateBits.Suffix011112
