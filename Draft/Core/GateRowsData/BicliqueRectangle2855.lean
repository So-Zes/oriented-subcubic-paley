module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle2855Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle2855Joint1
public import Draft.Core.GateRowsData.BicliqueRectangle2855Joint2
public import Draft.Core.GateRowsData.Hubs055NSound
public import Draft.Core.GateRowsData.Hubs333FSound
public import Draft.Core.GateRowsData.Hubs525FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F2855

def exteriorArea : Nat := (((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) ||| ((area5 ||| (area6 ||| area7)) ||| (area8 ||| (area9 ||| area10))))

theorem complete : Covered exteriorArea :=
  (((checked0.join checked1).join (checked2.join (checked3.join checked4))).join ((checked5.join (checked6.join checked7)).join (checked8.join (checked9.join checked10))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,5,5⟩ ⟨3,3,3⟩ false 1 &&& exteriorArea = Palette.area ⟨0,5,5⟩ ⟨3,3,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2855

namespace Seven.GateStar.Bank

theorem r055333525 : AllLabels ⟨0,5,5⟩ ⟨3,3,3⟩ ⟨5,2,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs055N.fits Hubs333F.fits Hubs525F.fits Hubs055N.sound Hubs333F.sound Hubs525F.sound false 1 Joint.F2855.selected Joint.F2855.complete

end Seven.GateStar.Bank
