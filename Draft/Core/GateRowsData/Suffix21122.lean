module

public import Draft.Core.GateRowsData.Suffix21122Slot0
public import Draft.Core.GateRowsData.Suffix21122Slot1
public import Draft.Core.GateRowsData.Suffix21122Slot2
public import Draft.Core.GateRowsData.Suffix21122Slot3

@[expose] public section

/-! # Port kinds and stored tables for the full exterior suffix -/

namespace Seven.GateBits.Suffix21122

def tables : List (Array Nat) := [Suffix21122Slot0.table, Suffix21122Slot1.table, Suffix21122Slot2.table, Suffix21122Slot3.table]

theorem fits : KindColumns [14, 14, 49, 49] 2 0 [.mark, .mark, .run, .run] tables :=
  KindColumns.cons Suffix21122Slot0.fits (KindColumns.cons Suffix21122Slot1.fits (KindColumns.cons Suffix21122Slot2.fits (KindColumns.cons Suffix21122Slot3.fits (KindColumns.nil 6 4))))

end Seven.GateBits.Suffix21122
