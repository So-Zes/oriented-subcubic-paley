module

public import Draft.Core.GateRowsData.Suffix21111

@[expose] public section

/-! # Reusing an exterior chart at another positive prefix length -/

namespace Seven.GateBits.Suffix31111

abbrev tables := Suffix21111.tables

theorem fits : KindColumns [14, 14, 14, 14] 3 0 [.mark, .mark, .mark, .mark] tables :=
  KindColumns.cons Suffix21111Slot0.fits (KindColumns.cons Suffix21111Slot1.fits (KindColumns.cons Suffix21111Slot2.fits (KindColumns.cons Suffix21111Slot3.fits (KindColumns.nil 7 4))))

end Seven.GateBits.Suffix31111
