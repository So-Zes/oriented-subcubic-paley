module

public import Draft.Core.GateRowsData.Suffix21211Slot0
public import Draft.Core.GateRowsData.Suffix21211Slot1
public import Draft.Core.GateRowsData.Suffix21211Slot2
public import Draft.Core.GateRowsData.Suffix21211Slot3

@[expose] public section

/-! # Port kinds and stored tables for the full exterior suffix -/

namespace Seven.GateBits.Suffix21211

def tables : List (Array Nat) := [Suffix21211Slot0.table, Suffix21211Slot1.table, Suffix21211Slot2.table, Suffix21211Slot3.table]

theorem fits : KindColumns [14, 49, 14, 14] 2 0 [.mark, .run, .mark, .mark] tables :=
  KindColumns.cons Suffix21211Slot0.fits (KindColumns.cons Suffix21211Slot1.fits (KindColumns.cons Suffix21211Slot2.fits (KindColumns.cons Suffix21211Slot3.fits (KindColumns.nil 6 4))))

end Seven.GateBits.Suffix21211
