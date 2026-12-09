module

public import Draft.Core.GateRowsData.Suffix21111Slot0
public import Draft.Core.GateRowsData.Suffix21111Slot1
public import Draft.Core.GateRowsData.Suffix21111Slot2
public import Draft.Core.GateRowsData.Suffix21111Slot3

@[expose] public section

/-! # Port kinds and stored tables for the full exterior suffix -/

namespace Seven.GateBits.Suffix21111

def tables : List (Array Nat) := [Suffix21111Slot0.table, Suffix21111Slot1.table, Suffix21111Slot2.table, Suffix21111Slot3.table]

theorem fits : KindColumns [14, 14, 14, 14] 2 0 [.mark, .mark, .mark, .mark] tables :=
  KindColumns.cons Suffix21111Slot0.fits (KindColumns.cons Suffix21111Slot1.fits (KindColumns.cons Suffix21111Slot2.fits (KindColumns.cons Suffix21111Slot3.fits (KindColumns.nil 6 4))))

end Seven.GateBits.Suffix21111
