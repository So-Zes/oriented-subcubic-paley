module

public import Draft.Core.GateRowsData.Suffix02111Slot0
public import Draft.Core.GateRowsData.Suffix02111Slot1
public import Draft.Core.GateRowsData.Suffix02111Slot2
public import Draft.Core.GateRowsData.Suffix02111Slot3

@[expose] public section

/-! # Port kinds and stored tables for the full exterior suffix -/

namespace Seven.GateBits.Suffix02111

def tables : List (Array Nat) := [Suffix02111Slot0.table, Suffix02111Slot1.table, Suffix02111Slot2.table, Suffix02111Slot3.table]

theorem fits : KindColumns [7, 14, 14, 14] 0 0 [.run, .mark, .mark, .mark] tables :=
  KindColumns.cons Suffix02111Slot0.fits (KindColumns.cons Suffix02111Slot1.fits (KindColumns.cons Suffix02111Slot2.fits (KindColumns.cons Suffix02111Slot3.fits (KindColumns.nil 4 4))))

end Seven.GateBits.Suffix02111
