module

public import Draft.Core.GateRowsData.Suffix01121Slot0
public import Draft.Core.GateRowsData.Suffix01121Slot1
public import Draft.Core.GateRowsData.Suffix01121Slot2
public import Draft.Core.GateRowsData.Suffix01121Slot3

@[expose] public section

/-! # Port kinds and stored tables for the full exterior suffix -/

namespace Seven.GateBits.Suffix01121

def tables : List (Array Nat) := [Suffix01121Slot0.table, Suffix01121Slot1.table, Suffix01121Slot2.table, Suffix01121Slot3.table]

theorem fits : KindColumns [2, 14, 49, 14] 0 0 [.mark, .mark, .run, .mark] tables :=
  KindColumns.cons Suffix01121Slot0.fits (KindColumns.cons Suffix01121Slot1.fits (KindColumns.cons Suffix01121Slot2.fits (KindColumns.cons Suffix01121Slot3.fits (KindColumns.nil 4 4))))

end Seven.GateBits.Suffix01121
