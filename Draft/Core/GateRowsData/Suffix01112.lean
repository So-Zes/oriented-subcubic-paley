module

public import Draft.Core.GateRowsData.Suffix01112Slot0
public import Draft.Core.GateRowsData.Suffix01112Slot1
public import Draft.Core.GateRowsData.Suffix01112Slot2
public import Draft.Core.GateRowsData.Suffix01112Slot3

@[expose] public section

/-! # Port kinds and stored tables for the full exterior suffix -/

namespace Seven.GateBits.Suffix01112

def tables : List (Array Nat) := [Suffix01112Slot0.table, Suffix01112Slot1.table, Suffix01112Slot2.table, Suffix01112Slot3.table]

theorem fits : KindColumns [2, 14, 14, 49] 0 0 [.mark, .mark, .mark, .run] tables :=
  KindColumns.cons Suffix01112Slot0.fits (KindColumns.cons Suffix01112Slot1.fits (KindColumns.cons Suffix01112Slot2.fits (KindColumns.cons Suffix01112Slot3.fits (KindColumns.nil 4 4))))

end Seven.GateBits.Suffix01112
