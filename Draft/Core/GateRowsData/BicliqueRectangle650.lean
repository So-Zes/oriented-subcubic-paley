module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle650Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle650Joint1
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs041FSound
public import Draft.Core.GateRowsData.Hubs214FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F650

def exteriorArea : Nat := (((area0 ||| (area1 ||| area2)) ||| ((area3 ||| area4) ||| (area5 ||| area6))) ||| (((area7 ||| area8) ||| (area9 ||| area10)) ||| ((area11 ||| area12) ||| (area13 ||| area14))))

theorem complete : Covered exteriorArea :=
  (((checked0.join (checked1.join checked2)).join ((checked3.join checked4).join (checked5.join checked6))).join (((checked7.join checked8).join (checked9.join checked10)).join ((checked11.join checked12).join (checked13.join checked14))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨0,4,1⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨0,4,1⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F650

namespace Seven.GateStar.Bank

theorem r002041214 : AllLabels ⟨0,0,2⟩ ⟨0,4,1⟩ ⟨2,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs041F.fits Hubs214F.fits Hubs002N.sound Hubs041F.sound Hubs214F.sound false 2 Joint.F650.selected Joint.F650.complete

end Seven.GateStar.Bank
