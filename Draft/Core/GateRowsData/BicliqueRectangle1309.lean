module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle1309Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle1309Joint1
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs125FSound
public import Draft.Core.GateRowsData.Hubs301FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F1309

def exteriorArea : Nat := (((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) ||| ((area5 ||| (area6 ||| area7)) ||| (area8 ||| (area9 ||| area10))))

theorem complete : Covered exteriorArea :=
  (((checked0.join checked1).join (checked2.join (checked3.join checked4))).join ((checked5.join (checked6.join checked7)).join (checked8.join (checked9.join checked10))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,1⟩ ⟨3,0,1⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,1⟩ ⟨3,0,1⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1309

namespace Seven.GateStar.Bank

theorem r011301125 : AllLabels ⟨0,1,1⟩ ⟨3,0,1⟩ ⟨1,2,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs011N.fits Hubs301F.fits Hubs125F.fits Hubs011N.sound Hubs301F.sound Hubs125F.sound false 2 Joint.F1309.selected Joint.F1309.complete

end Seven.GateStar.Bank
