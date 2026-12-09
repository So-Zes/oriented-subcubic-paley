module

public import Draft.Core.GateRowsData.Suffix021111Slot0
public import Draft.Core.GateRowsData.Suffix021111Slot1
public import Draft.Core.GateRowsData.Suffix021111Slot2
public import Draft.Core.GateRowsData.Suffix021111Slot3
public import Draft.Core.GateRowsData.Suffix021111Slot4

@[expose] public section

/-! # Port kinds and stored tables for the full exterior suffix -/

namespace Seven.GateBits.Suffix021111

def tables : List (Array Nat) := [Suffix021111Slot0.table, Suffix021111Slot1.table, Suffix021111Slot2.table, Suffix021111Slot3.table, Suffix021111Slot4.table]

theorem fits : KindColumns [7, 14, 14, 14, 14] 0 0 [.run, .mark, .mark, .mark, .mark] tables :=
  KindColumns.cons Suffix021111Slot0.fits (KindColumns.cons Suffix021111Slot1.fits (KindColumns.cons Suffix021111Slot2.fits (KindColumns.cons Suffix021111Slot3.fits (KindColumns.cons Suffix021111Slot4.fits (KindColumns.nil 5 5)))))

end Seven.GateBits.Suffix021111
