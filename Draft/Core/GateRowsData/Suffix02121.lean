module

public import Draft.Core.GateRowsData.Suffix02121Slot0
public import Draft.Core.GateRowsData.Suffix02121Slot1
public import Draft.Core.GateRowsData.Suffix02121Slot2
public import Draft.Core.GateRowsData.Suffix02121Slot3

@[expose] public section

/-! # Port kinds and stored tables for the full exterior suffix -/

namespace Seven.GateBits.Suffix02121

def tables : List (Array Nat) := [Suffix02121Slot0.table, Suffix02121Slot1.table, Suffix02121Slot2.table, Suffix02121Slot3.table]

theorem fits : KindColumns [7, 14, 49, 14] 0 0 [.run, .mark, .run, .mark] tables :=
  KindColumns.cons Suffix02121Slot0.fits (KindColumns.cons Suffix02121Slot1.fits (KindColumns.cons Suffix02121Slot2.fits (KindColumns.cons Suffix02121Slot3.fits (KindColumns.nil 4 4))))

end Seven.GateBits.Suffix02121
