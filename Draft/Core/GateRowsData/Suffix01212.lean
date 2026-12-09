module

public import Draft.Core.GateRowsData.Suffix01212Slot0
public import Draft.Core.GateRowsData.Suffix01212Slot1
public import Draft.Core.GateRowsData.Suffix01212Slot2
public import Draft.Core.GateRowsData.Suffix01212Slot3

@[expose] public section

/-! # Port kinds and stored tables for the full exterior suffix -/

namespace Seven.GateBits.Suffix01212

def tables : List (Array Nat) := [Suffix01212Slot0.table, Suffix01212Slot1.table, Suffix01212Slot2.table, Suffix01212Slot3.table]

theorem fits : KindColumns [2, 49, 14, 49] 0 0 [.mark, .run, .mark, .run] tables :=
  KindColumns.cons Suffix01212Slot0.fits (KindColumns.cons Suffix01212Slot1.fits (KindColumns.cons Suffix01212Slot2.fits (KindColumns.cons Suffix01212Slot3.fits (KindColumns.nil 4 4))))

end Seven.GateBits.Suffix01212
