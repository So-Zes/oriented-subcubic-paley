module

public import Draft.Core.GateRowsData.Suffix22112Slot0
public import Draft.Core.GateRowsData.Suffix22112Slot1
public import Draft.Core.GateRowsData.Suffix22112Slot2
public import Draft.Core.GateRowsData.Suffix22112Slot3

@[expose] public section

/-! # Port kinds and stored tables for the full exterior suffix -/

namespace Seven.GateBits.Suffix22112

def tables : List (Array Nat) := [Suffix22112Slot0.table, Suffix22112Slot1.table, Suffix22112Slot2.table, Suffix22112Slot3.table]

theorem fits : KindColumns [49, 14, 14, 49] 2 0 [.run, .mark, .mark, .run] tables :=
  KindColumns.cons Suffix22112Slot0.fits (KindColumns.cons Suffix22112Slot1.fits (KindColumns.cons Suffix22112Slot2.fits (KindColumns.cons Suffix22112Slot3.fits (KindColumns.nil 6 4))))

end Seven.GateBits.Suffix22112
