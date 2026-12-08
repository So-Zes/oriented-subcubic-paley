import Draft.Core.GateStarPaletteCover
import Draft.Core.GateRowsData.BicliqueRectangle290Joint0
import Draft.Core.GateRowsData.BicliqueRectangle290Joint1
import Draft.Core.GateRowsData.Hubs001NSound
import Draft.Core.GateRowsData.Hubs131FSound
import Draft.Core.GateRowsData.Hubs422FSound

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F290

def exteriorArea : Nat := (((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) ||| ((area5 ||| area6) ||| (area7 ||| (area8 ||| area9))))

theorem complete : Covered exteriorArea :=
  (((checked0.join checked1).join (checked2.join (checked3.join checked4))).join ((checked5.join checked6).join (checked7.join (checked8.join checked9))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,3,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,3,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F290

namespace Seven.GateStar.Bank

theorem r001131422 : AllLabels ⟨0,0,1⟩ ⟨1,3,1⟩ ⟨4,2,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs131F.fits Hubs422F.fits Hubs001N.sound Hubs131F.sound Hubs422F.sound true 2 Joint.F290.selected Joint.F290.complete

end Seven.GateStar.Bank
