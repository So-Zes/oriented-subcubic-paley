module

public import Draft.Core.GateRowsData.Suffix22111Slot0
public import Draft.Core.GateRowsData.Suffix22111Slot1
public import Draft.Core.GateRowsData.Suffix22111Slot2
public import Draft.Core.GateRowsData.Suffix22111Slot3

@[expose] public section

/-! # Port kinds and stored tables for the full exterior suffix -/

namespace Seven.GateBits.Suffix22111

def tables : List (Array Nat) := [Suffix22111Slot0.table, Suffix22111Slot1.table, Suffix22111Slot2.table, Suffix22111Slot3.table]

theorem fits : KindColumns [49, 14, 14, 14] 2 0 [.run, .mark, .mark, .mark] tables :=
  KindColumns.cons Suffix22111Slot0.fits (KindColumns.cons Suffix22111Slot1.fits (KindColumns.cons Suffix22111Slot2.fits (KindColumns.cons Suffix22111Slot3.fits (KindColumns.nil 6 4))))

end Seven.GateBits.Suffix22111
