module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle1723Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle1723Joint1
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs131FSound
public import Draft.Core.GateRowsData.Hubs221FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F1723

def exteriorArea : Nat := (((area0 ||| area1) ||| (area2 ||| area3)) ||| ((area4 ||| area5) ||| (area6 ||| (area7 ||| area8))))

theorem complete : Covered exteriorArea :=
  (((checked0.join checked1).join (checked2.join checked3)).join ((checked4.join checked5).join (checked6.join (checked7.join checked8))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨1,3,1⟩ true 0 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨1,3,1⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1723

namespace Seven.GateStar.Bank

theorem r013131221 : AllLabels ⟨0,1,3⟩ ⟨1,3,1⟩ ⟨2,2,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs131F.fits Hubs221F.fits Hubs013N.sound Hubs131F.sound Hubs221F.sound true 0 Joint.F1723.selected Joint.F1723.complete

end Seven.GateStar.Bank
