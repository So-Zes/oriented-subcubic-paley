module

public import Draft.Core.GateRowsData.Suffix21112Slot0
public import Draft.Core.GateRowsData.Suffix21112Slot1
public import Draft.Core.GateRowsData.Suffix21112Slot2
public import Draft.Core.GateRowsData.Suffix21112Slot3

@[expose] public section

/-! # Port kinds and stored tables for the full exterior suffix -/

namespace Seven.GateBits.Suffix21112

def tables : List (Array Nat) := [Suffix21112Slot0.table, Suffix21112Slot1.table, Suffix21112Slot2.table, Suffix21112Slot3.table]

theorem fits : KindColumns [14, 14, 14, 49] 2 0 [.mark, .mark, .mark, .run] tables :=
  KindColumns.cons Suffix21112Slot0.fits (KindColumns.cons Suffix21112Slot1.fits (KindColumns.cons Suffix21112Slot2.fits (KindColumns.cons Suffix21112Slot3.fits (KindColumns.nil 6 4))))

end Seven.GateBits.Suffix21112
