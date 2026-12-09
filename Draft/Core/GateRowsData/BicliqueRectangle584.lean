module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle584Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle584Joint1
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs014FSound
public import Draft.Core.GateRowsData.Hubs241FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F584

def exteriorArea : Nat := (((area0 ||| (area1 ||| area2)) ||| ((area3 ||| area4) ||| (area5 ||| area6))) ||| ((area7 ||| (area8 ||| area9)) ||| ((area10 ||| area11) ||| (area12 ||| area13))))

theorem complete : Covered exteriorArea :=
  (((checked0.join (checked1.join checked2)).join ((checked3.join checked4).join (checked5.join checked6))).join ((checked7.join (checked8.join checked9)).join ((checked10.join checked11).join (checked12.join checked13))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨0,1,4⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨0,1,4⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F584

namespace Seven.GateStar.Bank

theorem r002014241 : AllLabels ⟨0,0,2⟩ ⟨0,1,4⟩ ⟨2,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs014F.fits Hubs241F.fits Hubs002N.sound Hubs014F.sound Hubs241F.sound false 2 Joint.F584.selected Joint.F584.complete

end Seven.GateStar.Bank
