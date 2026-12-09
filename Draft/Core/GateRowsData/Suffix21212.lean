module

public import Draft.Core.GateRowsData.Suffix21212Slot0
public import Draft.Core.GateRowsData.Suffix21212Slot1
public import Draft.Core.GateRowsData.Suffix21212Slot2
public import Draft.Core.GateRowsData.Suffix21212Slot3

@[expose] public section

/-! # Port kinds and stored tables for the full exterior suffix -/

namespace Seven.GateBits.Suffix21212

def tables : List (Array Nat) := [Suffix21212Slot0.table, Suffix21212Slot1.table, Suffix21212Slot2.table, Suffix21212Slot3.table]

theorem fits : KindColumns [14, 49, 14, 49] 2 0 [.mark, .run, .mark, .run] tables :=
  KindColumns.cons Suffix21212Slot0.fits (KindColumns.cons Suffix21212Slot1.fits (KindColumns.cons Suffix21212Slot2.fits (KindColumns.cons Suffix21212Slot3.fits (KindColumns.nil 6 4))))

end Seven.GateBits.Suffix21212
