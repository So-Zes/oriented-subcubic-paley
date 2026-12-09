module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle2498Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle2498Joint1
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs443FSound
public import Draft.Core.GateRowsData.Hubs551FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F2498

def exteriorArea : Nat := (((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) ||| ((area5 ||| (area6 ||| area7)) ||| (area8 ||| (area9 ||| area10))))

theorem complete : Covered exteriorArea :=
  (((checked0.join checked1).join (checked2.join (checked3.join checked4))).join ((checked5.join (checked6.join checked7)).join (checked8.join (checked9.join checked10))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2498

namespace Seven.GateStar.Bank

theorem r034443551 : AllLabels ⟨0,3,4⟩ ⟨4,4,3⟩ ⟨5,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs443F.fits Hubs551F.fits Hubs034N.sound Hubs443F.sound Hubs551F.sound true 1 Joint.F2498.selected Joint.F2498.complete

end Seven.GateStar.Bank
