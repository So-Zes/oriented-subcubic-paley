module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle2320Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle2320Joint1
public import Draft.Core.GateRowsData.BicliqueRectangle2320Joint2
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs025NSound
public import Draft.Core.GateRowsData.Hubs252FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F2320

def exteriorArea : Nat := (((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) ||| ((area5 ||| area6) ||| (area7 ||| (area8 ||| area9))))

theorem complete : Covered exteriorArea :=
  (((checked0.join checked1).join (checked2.join (checked3.join checked4))).join ((checked5.join checked6).join (checked7.join (checked8.join checked9))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,5⟩ ⟨0,0,0⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,5⟩ ⟨0,0,0⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2320

namespace Seven.GateStar.Bank

theorem r025000252 : AllLabels ⟨0,2,5⟩ ⟨0,0,0⟩ ⟨2,5,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs025N.fits Hubs000F.fits Hubs252F.fits Hubs025N.sound Hubs000F.sound Hubs252F.sound false 1 Joint.F2320.selected Joint.F2320.complete

end Seven.GateStar.Bank
