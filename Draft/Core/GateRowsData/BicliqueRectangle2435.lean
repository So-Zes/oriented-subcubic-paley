module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle2435Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle2435Joint1
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs431FSound
public import Draft.Core.GateRowsData.Hubs545FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F2435

def exteriorArea : Nat := (((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) ||| ((area5 ||| (area6 ||| area7)) ||| (area8 ||| (area9 ||| area10))))

theorem complete : Covered exteriorArea :=
  (((checked0.join checked1).join (checked2.join (checked3.join checked4))).join ((checked5.join (checked6.join checked7)).join (checked8.join (checked9.join checked10))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,3,1⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,3,1⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2435

namespace Seven.GateStar.Bank

theorem r034431545 : AllLabels ⟨0,3,4⟩ ⟨4,3,1⟩ ⟨5,4,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs431F.fits Hubs545F.fits Hubs034N.sound Hubs431F.sound Hubs545F.sound true 0 Joint.F2435.selected Joint.F2435.complete

end Seven.GateStar.Bank
