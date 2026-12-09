module

public import Draft.Core.GateRowsData.Suffix21221Slot0
public import Draft.Core.GateRowsData.Suffix21221Slot1
public import Draft.Core.GateRowsData.Suffix21221Slot2
public import Draft.Core.GateRowsData.Suffix21221Slot3

@[expose] public section

/-! # Port kinds and stored tables for the full exterior suffix -/

namespace Seven.GateBits.Suffix21221

def tables : List (Array Nat) := [Suffix21221Slot0.table, Suffix21221Slot1.table, Suffix21221Slot2.table, Suffix21221Slot3.table]

theorem fits : KindColumns [14, 49, 49, 14] 2 0 [.mark, .run, .run, .mark] tables :=
  KindColumns.cons Suffix21221Slot0.fits (KindColumns.cons Suffix21221Slot1.fits (KindColumns.cons Suffix21221Slot2.fits (KindColumns.cons Suffix21221Slot3.fits (KindColumns.nil 6 4))))

end Seven.GateBits.Suffix21221
