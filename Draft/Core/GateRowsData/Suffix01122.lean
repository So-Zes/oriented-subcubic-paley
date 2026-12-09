module

public import Draft.Core.GateRowsData.Suffix01122Slot0
public import Draft.Core.GateRowsData.Suffix01122Slot1
public import Draft.Core.GateRowsData.Suffix01122Slot2
public import Draft.Core.GateRowsData.Suffix01122Slot3

@[expose] public section

/-! # Port kinds and stored tables for the full exterior suffix -/

namespace Seven.GateBits.Suffix01122

def tables : List (Array Nat) := [Suffix01122Slot0.table, Suffix01122Slot1.table, Suffix01122Slot2.table, Suffix01122Slot3.table]

theorem fits : KindColumns [2, 14, 49, 49] 0 0 [.mark, .mark, .run, .run] tables :=
  KindColumns.cons Suffix01122Slot0.fits (KindColumns.cons Suffix01122Slot1.fits (KindColumns.cons Suffix01122Slot2.fits (KindColumns.cons Suffix01122Slot3.fits (KindColumns.nil 4 4))))

end Seven.GateBits.Suffix01122
