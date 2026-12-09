module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle1600Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle1600Joint1
public import Draft.Core.GateRowsData.Hubs012NSound
public import Draft.Core.GateRowsData.Hubs124FSound
public import Draft.Core.GateRowsData.Hubs301FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F1600

def exteriorArea : Nat := (((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5))) ||| ((area6 ||| (area7 ||| area8)) ||| ((area9 ||| area10) ||| (area11 ||| area12))))

theorem complete : Covered exteriorArea :=
  (((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5))).join ((checked6.join (checked7.join checked8)).join ((checked9.join checked10).join (checked11.join checked12))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,2⟩ ⟨3,0,1⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,2⟩ ⟨3,0,1⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1600

namespace Seven.GateStar.Bank

theorem r012301124 : AllLabels ⟨0,1,2⟩ ⟨3,0,1⟩ ⟨1,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs012N.fits Hubs301F.fits Hubs124F.fits Hubs012N.sound Hubs301F.sound Hubs124F.sound false 2 Joint.F1600.selected Joint.F1600.complete

end Seven.GateStar.Bank
