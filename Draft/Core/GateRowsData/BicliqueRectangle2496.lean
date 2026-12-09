module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle2496Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle2496Joint1
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs443FSound
public import Draft.Core.GateRowsData.Hubs542FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F2496

def exteriorArea : Nat := (((area0 ||| area1) ||| (area2 ||| area3)) ||| ((area4 ||| area5) ||| (area6 ||| (area7 ||| area8))))

theorem complete : Covered exteriorArea :=
  (((checked0.join checked1).join (checked2.join checked3)).join ((checked4.join checked5).join (checked6.join (checked7.join checked8))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2496

namespace Seven.GateStar.Bank

theorem r034443542 : AllLabels ⟨0,3,4⟩ ⟨4,4,3⟩ ⟨5,4,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs443F.fits Hubs542F.fits Hubs034N.sound Hubs443F.sound Hubs542F.sound true 0 Joint.F2496.selected Joint.F2496.complete

end Seven.GateStar.Bank
