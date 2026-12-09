module

public import Draft.Core.GateRowsData.Suffix011111Slot0
public import Draft.Core.GateRowsData.Suffix011111Slot1
public import Draft.Core.GateRowsData.Suffix011111Slot2
public import Draft.Core.GateRowsData.Suffix011111Slot3
public import Draft.Core.GateRowsData.Suffix011111Slot4

@[expose] public section

/-! # Port kinds and stored tables for the full exterior suffix -/

namespace Seven.GateBits.Suffix011111

def tables : List (Array Nat) := [Suffix011111Slot0.table, Suffix011111Slot1.table, Suffix011111Slot2.table, Suffix011111Slot3.table, Suffix011111Slot4.table]

theorem fits : KindColumns [2, 14, 14, 14, 14] 0 0 [.mark, .mark, .mark, .mark, .mark] tables :=
  KindColumns.cons Suffix011111Slot0.fits (KindColumns.cons Suffix011111Slot1.fits (KindColumns.cons Suffix011111Slot2.fits (KindColumns.cons Suffix011111Slot3.fits (KindColumns.cons Suffix011111Slot4.fits (KindColumns.nil 5 5)))))

end Seven.GateBits.Suffix011111
