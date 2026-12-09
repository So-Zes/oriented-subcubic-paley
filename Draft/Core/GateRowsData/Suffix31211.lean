module

public import Draft.Core.GateRowsData.Suffix21211

@[expose] public section

/-! # Reusing an exterior chart at another positive prefix length -/

namespace Seven.GateBits.Suffix31211

abbrev tables := Suffix21211.tables

theorem fits : KindColumns [14, 49, 14, 14] 3 0 [.mark, .run, .mark, .mark] tables :=
  KindColumns.cons Suffix21211Slot0.fits (KindColumns.cons Suffix21211Slot1.fits (KindColumns.cons Suffix21211Slot2.fits (KindColumns.cons Suffix21211Slot3.fits (KindColumns.nil 7 4))))

end Seven.GateBits.Suffix31211
