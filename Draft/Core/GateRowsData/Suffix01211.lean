module

public import Draft.Core.GateRowsData.Suffix01211Slot0
public import Draft.Core.GateRowsData.Suffix01211Slot1
public import Draft.Core.GateRowsData.Suffix01211Slot2
public import Draft.Core.GateRowsData.Suffix01211Slot3

@[expose] public section

/-! # Port kinds and stored tables for the full exterior suffix -/

namespace Seven.GateBits.Suffix01211

def tables : List (Array Nat) := [Suffix01211Slot0.table, Suffix01211Slot1.table, Suffix01211Slot2.table, Suffix01211Slot3.table]

theorem fits : KindColumns [2, 49, 14, 14] 0 0 [.mark, .run, .mark, .mark] tables :=
  KindColumns.cons Suffix01211Slot0.fits (KindColumns.cons Suffix01211Slot1.fits (KindColumns.cons Suffix01211Slot2.fits (KindColumns.cons Suffix01211Slot3.fits (KindColumns.nil 4 4))))

end Seven.GateBits.Suffix01211
