import Draft.Core.GateStarPaletteCover
import Draft.Core.GateRowsData.BicliqueRectangle365Joint0
import Draft.Core.GateRowsData.BicliqueRectangle365Joint1
import Draft.Core.GateRowsData.Hubs001NSound
import Draft.Core.GateRowsData.Hubs140FSound
import Draft.Core.GateRowsData.Hubs422FSound

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F365

def exteriorArea : Nat := (((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5))) ||| ((area6 ||| (area7 ||| area8)) ||| ((area9 ||| area10) ||| (area11 ||| area12))))

theorem complete : Covered exteriorArea :=
  (((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5))).join ((checked6.join (checked7.join checked8)).join ((checked9.join checked10).join (checked11.join checked12))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F365

namespace Seven.GateStar.Bank

theorem r001140422 : AllLabels ⟨0,0,1⟩ ⟨1,4,0⟩ ⟨4,2,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs140F.fits Hubs422F.fits Hubs001N.sound Hubs140F.sound Hubs422F.sound true 1 Joint.F365.selected Joint.F365.complete

end Seven.GateStar.Bank
