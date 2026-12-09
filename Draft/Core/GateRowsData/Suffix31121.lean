module

public import Draft.Core.GateRowsData.Suffix21121

@[expose] public section

/-! # Reusing an exterior chart at another positive prefix length -/

namespace Seven.GateBits.Suffix31121

abbrev tables := Suffix21121.tables

theorem fits : KindColumns [14, 14, 49, 14] 3 0 [.mark, .mark, .run, .mark] tables :=
  KindColumns.cons Suffix21121Slot0.fits (KindColumns.cons Suffix21121Slot1.fits (KindColumns.cons Suffix21121Slot2.fits (KindColumns.cons Suffix21121Slot3.fits (KindColumns.nil 7 4))))

end Seven.GateBits.Suffix31121
