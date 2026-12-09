module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle1618Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle1618Joint1
public import Draft.Core.GateRowsData.Hubs012NSound
public import Draft.Core.GateRowsData.Hubs151FSound
public import Draft.Core.GateRowsData.Hubs310FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F1618

def exteriorArea : Nat := (((area0 ||| (area1 ||| area2)) ||| ((area3 ||| area4) ||| (area5 ||| area6))) ||| ((area7 ||| (area8 ||| area9)) ||| ((area10 ||| area11) ||| (area12 ||| area13))))

theorem complete : Covered exteriorArea :=
  (((checked0.join (checked1.join checked2)).join ((checked3.join checked4).join (checked5.join checked6))).join ((checked7.join (checked8.join checked9)).join ((checked10.join checked11).join (checked12.join checked13))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,2⟩ ⟨3,1,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,2⟩ ⟨3,1,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1618

namespace Seven.GateStar.Bank

theorem r012310151 : AllLabels ⟨0,1,2⟩ ⟨3,1,0⟩ ⟨1,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs012N.fits Hubs310F.fits Hubs151F.fits Hubs012N.sound Hubs310F.sound Hubs151F.sound false 2 Joint.F1618.selected Joint.F1618.complete

end Seven.GateStar.Bank
