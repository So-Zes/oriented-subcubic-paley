module

public import Draft.Core.GateRowsData.Suffix111111Slot0
public import Draft.Core.GateRowsData.Suffix111111Slot1
public import Draft.Core.GateRowsData.Suffix111111Slot2
public import Draft.Core.GateRowsData.Suffix111111Slot3
public import Draft.Core.GateRowsData.Suffix111111Slot4

@[expose] public section

/-! # Port kinds and stored tables for the full exterior suffix -/

namespace Seven.GateBits.Suffix111111

def tables : List (Array Nat) := [Suffix111111Slot0.table, Suffix111111Slot1.table, Suffix111111Slot2.table, Suffix111111Slot3.table, Suffix111111Slot4.table]

theorem fits : KindColumns [14, 14, 14, 14, 14] 1 0 [.mark, .mark, .mark, .mark, .mark] tables :=
  KindColumns.cons Suffix111111Slot0.fits (KindColumns.cons Suffix111111Slot1.fits (KindColumns.cons Suffix111111Slot2.fits (KindColumns.cons Suffix111111Slot3.fits (KindColumns.cons Suffix111111Slot4.fits (KindColumns.nil 6 5)))))

end Seven.GateBits.Suffix111111
