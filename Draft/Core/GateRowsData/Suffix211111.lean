module

public import Draft.Core.GateRowsData.Suffix111111

@[expose] public section

/-! # Reusing an exterior chart at another positive prefix length -/

namespace Seven.GateBits.Suffix211111

abbrev tables := Suffix111111.tables

theorem fits : KindColumns [14, 14, 14, 14, 14] 2 0 [.mark, .mark, .mark, .mark, .mark] tables :=
  KindColumns.cons Suffix111111Slot0.fits (KindColumns.cons Suffix111111Slot1.fits (KindColumns.cons Suffix111111Slot2.fits (KindColumns.cons Suffix111111Slot3.fits (KindColumns.cons Suffix111111Slot4.fits (KindColumns.nil 7 5)))))

end Seven.GateBits.Suffix211111
