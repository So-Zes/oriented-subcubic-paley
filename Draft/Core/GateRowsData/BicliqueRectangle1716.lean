module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle1716Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle1716Joint1
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs122FSound
public import Draft.Core.GateRowsData.Hubs131FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F1716

def exteriorArea : Nat := (((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) ||| ((area5 ||| (area6 ||| area7)) ||| (area8 ||| (area9 ||| area10))))

theorem complete : Covered exteriorArea :=
  (((checked0.join checked1).join (checked2.join (checked3.join checked4))).join ((checked5.join (checked6.join checked7)).join (checked8.join (checked9.join checked10))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨1,3,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨1,3,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1716

namespace Seven.GateStar.Bank

theorem r013131122 : AllLabels ⟨0,1,3⟩ ⟨1,3,1⟩ ⟨1,2,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs131F.fits Hubs122F.fits Hubs013N.sound Hubs131F.sound Hubs122F.sound true 2 Joint.F1716.selected Joint.F1716.complete

end Seven.GateStar.Bank
