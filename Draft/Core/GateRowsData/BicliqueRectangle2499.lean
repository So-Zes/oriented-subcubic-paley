module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle2499Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle2499Joint1
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs444FSound
public import Draft.Core.GateRowsData.Hubs451FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F2499

def exteriorArea : Nat := ((((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) ||| ((area5 ||| area6) ||| (area7 ||| (area8 ||| area9)))) ||| (((area10 ||| area11) ||| (area12 ||| (area13 ||| area14))) ||| ((area15 ||| (area16 ||| area17)) ||| (area18 ||| (area19 ||| area20)))))

theorem complete : Covered exteriorArea :=
  ((((checked0.join checked1).join (checked2.join (checked3.join checked4))).join ((checked5.join checked6).join (checked7.join (checked8.join checked9)))).join (((checked10.join checked11).join (checked12.join (checked13.join checked14))).join ((checked15.join (checked16.join checked17)).join (checked18.join (checked19.join checked20)))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,4,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,4,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F2499

namespace Seven.GateStar.Bank

theorem r034444451 : AllLabels ⟨0,3,4⟩ ⟨4,4,4⟩ ⟨4,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs444F.fits Hubs451F.fits Hubs034N.sound Hubs444F.sound Hubs451F.sound true 2 Joint.F2499.selected Joint.F2499.complete

end Seven.GateStar.Bank
