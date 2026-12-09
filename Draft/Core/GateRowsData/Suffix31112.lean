module

public import Draft.Core.GateRowsData.Suffix21112

@[expose] public section

/-! # Reusing an exterior chart at another positive prefix length -/

namespace Seven.GateBits.Suffix31112

abbrev tables := Suffix21112.tables

theorem fits : KindColumns [14, 14, 14, 49] 3 0 [.mark, .mark, .mark, .run] tables :=
  KindColumns.cons Suffix21112Slot0.fits (KindColumns.cons Suffix21112Slot1.fits (KindColumns.cons Suffix21112Slot2.fits (KindColumns.cons Suffix21112Slot3.fits (KindColumns.nil 7 4))))

end Seven.GateBits.Suffix31112
