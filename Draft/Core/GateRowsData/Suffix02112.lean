module

public import Draft.Core.GateRowsData.Suffix02112Slot0
public import Draft.Core.GateRowsData.Suffix02112Slot1
public import Draft.Core.GateRowsData.Suffix02112Slot2
public import Draft.Core.GateRowsData.Suffix02112Slot3

@[expose] public section

/-! # Port kinds and stored tables for the full exterior suffix -/

namespace Seven.GateBits.Suffix02112

def tables : List (Array Nat) := [Suffix02112Slot0.table, Suffix02112Slot1.table, Suffix02112Slot2.table, Suffix02112Slot3.table]

theorem fits : KindColumns [7, 14, 14, 49] 0 0 [.run, .mark, .mark, .run] tables :=
  KindColumns.cons Suffix02112Slot0.fits (KindColumns.cons Suffix02112Slot1.fits (KindColumns.cons Suffix02112Slot2.fits (KindColumns.cons Suffix02112Slot3.fits (KindColumns.nil 4 4))))

end Seven.GateBits.Suffix02112
