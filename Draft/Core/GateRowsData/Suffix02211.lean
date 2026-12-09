module

public import Draft.Core.GateRowsData.Suffix02211Slot0
public import Draft.Core.GateRowsData.Suffix02211Slot1
public import Draft.Core.GateRowsData.Suffix02211Slot2
public import Draft.Core.GateRowsData.Suffix02211Slot3

@[expose] public section

/-! # Port kinds and stored tables for the full exterior suffix -/

namespace Seven.GateBits.Suffix02211

def tables : List (Array Nat) := [Suffix02211Slot0.table, Suffix02211Slot1.table, Suffix02211Slot2.table, Suffix02211Slot3.table]

theorem fits : KindColumns [7, 49, 14, 14] 0 0 [.run, .run, .mark, .mark] tables :=
  KindColumns.cons Suffix02211Slot0.fits (KindColumns.cons Suffix02211Slot1.fits (KindColumns.cons Suffix02211Slot2.fits (KindColumns.cons Suffix02211Slot3.fits (KindColumns.nil 4 4))))

end Seven.GateBits.Suffix02211
