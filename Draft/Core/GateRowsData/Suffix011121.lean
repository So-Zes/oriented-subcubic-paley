module

public import Draft.Core.GateRowsData.Suffix011121Slot0
public import Draft.Core.GateRowsData.Suffix011121Slot1
public import Draft.Core.GateRowsData.Suffix011121Slot2
public import Draft.Core.GateRowsData.Suffix011121Slot3
public import Draft.Core.GateRowsData.Suffix011121Slot4

@[expose] public section

/-! # Port kinds and stored tables for the full exterior suffix -/

namespace Seven.GateBits.Suffix011121

def tables : List (Array Nat) := [Suffix011121Slot0.table, Suffix011121Slot1.table, Suffix011121Slot2.table, Suffix011121Slot3.table, Suffix011121Slot4.table]

theorem fits : KindColumns [2, 14, 14, 49, 14] 0 0 [.mark, .mark, .mark, .run, .mark] tables :=
  KindColumns.cons Suffix011121Slot0.fits (KindColumns.cons Suffix011121Slot1.fits (KindColumns.cons Suffix011121Slot2.fits (KindColumns.cons Suffix011121Slot3.fits (KindColumns.cons Suffix011121Slot4.fits (KindColumns.nil 5 5)))))

end Seven.GateBits.Suffix011121
