module

public import Draft.Core.GateRowsData.Suffix01221Slot0
public import Draft.Core.GateRowsData.Suffix01221Slot1
public import Draft.Core.GateRowsData.Suffix01221Slot2
public import Draft.Core.GateRowsData.Suffix01221Slot3

@[expose] public section

/-! # Port kinds and stored tables for the full exterior suffix -/

namespace Seven.GateBits.Suffix01221

def tables : List (Array Nat) := [Suffix01221Slot0.table, Suffix01221Slot1.table, Suffix01221Slot2.table, Suffix01221Slot3.table]

theorem fits : KindColumns [2, 49, 49, 14] 0 0 [.mark, .run, .run, .mark] tables :=
  KindColumns.cons Suffix01221Slot0.fits (KindColumns.cons Suffix01221Slot1.fits (KindColumns.cons Suffix01221Slot2.fits (KindColumns.cons Suffix01221Slot3.fits (KindColumns.nil 4 4))))

end Seven.GateBits.Suffix01221
