import Draft.Core.GateStarPaletteCover
import Draft.Core.GateRowsData.BicliqueRectangle243Joint0
import Draft.Core.GateRowsData.BicliqueRectangle243Joint1
import Draft.Core.GateRowsData.Hubs001NSound
import Draft.Core.GateRowsData.Hubs114FSound
import Draft.Core.GateRowsData.Hubs151FSound

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F243

def exteriorArea : Nat := ((((area0 ||| area1) ||| (area2 ||| area3)) ||| ((area4 ||| area5) ||| (area6 ||| area7))) ||| (((area8 ||| area9) ||| (area10 ||| area11)) ||| ((area12 ||| area13) ||| (area14 ||| (area15 ||| area16)))))

theorem complete : Covered exteriorArea :=
  ((((checked0.join checked1).join (checked2.join checked3)).join ((checked4.join checked5).join (checked6.join checked7))).join (((checked8.join checked9).join (checked10.join checked11)).join ((checked12.join checked13).join (checked14.join (checked15.join checked16)))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,1,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,1,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F243

namespace Seven.GateStar.Bank

theorem r001114151 : AllLabels ⟨0,0,1⟩ ⟨1,1,4⟩ ⟨1,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs114F.fits Hubs151F.fits Hubs001N.sound Hubs114F.sound Hubs151F.sound true 2 Joint.F243.selected Joint.F243.complete

end Seven.GateStar.Bank
