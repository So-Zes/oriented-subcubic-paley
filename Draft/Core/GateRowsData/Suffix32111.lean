module

public import Draft.Core.GateRowsData.Suffix22111

@[expose] public section

/-! # Reusing an exterior chart at another positive prefix length -/

namespace Seven.GateBits.Suffix32111

abbrev tables := Suffix22111.tables

theorem fits : KindColumns [49, 14, 14, 14] 3 0 [.run, .mark, .mark, .mark] tables :=
  KindColumns.cons Suffix22111Slot0.fits (KindColumns.cons Suffix22111Slot1.fits (KindColumns.cons Suffix22111Slot2.fits (KindColumns.cons Suffix22111Slot3.fits (KindColumns.nil 7 4))))

end Seven.GateBits.Suffix32111
