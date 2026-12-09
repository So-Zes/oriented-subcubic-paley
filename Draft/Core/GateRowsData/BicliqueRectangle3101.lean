module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle3101Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle3101Joint1
public import Draft.Core.GateRowsData.Hubs134NSound
public import Draft.Core.GateRowsData.Hubs431FSound
public import Draft.Core.GateRowsData.Hubs454FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F3101

def exteriorArea : Nat := ((((area0 ||| area1) ||| (area2 ||| area3)) ||| ((area4 ||| area5) ||| (area6 ||| area7))) ||| (((area8 ||| area9) ||| (area10 ||| area11)) ||| ((area12 ||| area13) ||| (area14 ||| (area15 ||| area16)))))

theorem complete : Covered exteriorArea :=
  ((((checked0.join checked1).join (checked2.join checked3)).join ((checked4.join checked5).join (checked6.join checked7))).join (((checked8.join checked9).join (checked10.join checked11)).join ((checked12.join checked13).join (checked14.join (checked15.join checked16)))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,3,4⟩ ⟨4,3,1⟩ true 2 &&& exteriorArea = Palette.area ⟨1,3,4⟩ ⟨4,3,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F3101

namespace Seven.GateStar.Bank

theorem r134431454 : AllLabels ⟨1,3,4⟩ ⟨4,3,1⟩ ⟨4,5,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs134N.fits Hubs431F.fits Hubs454F.fits Hubs134N.sound Hubs431F.sound Hubs454F.sound true 2 Joint.F3101.selected Joint.F3101.complete

end Seven.GateStar.Bank
