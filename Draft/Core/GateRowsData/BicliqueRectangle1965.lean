module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle1965Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle1965Joint1
public import Draft.Core.GateRowsData.Hubs014NSound
public import Draft.Core.GateRowsData.Hubs131FSound
public import Draft.Core.GateRowsData.Hubs211FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F1965

def exteriorArea : Nat := ((((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) ||| ((area5 ||| (area6 ||| area7)) ||| (area8 ||| (area9 ||| area10)))) ||| (((area11 ||| area12) ||| (area13 ||| (area14 ||| area15))) ||| ((area16 ||| (area17 ||| area18)) ||| (area19 ||| (area20 ||| area21)))))

theorem complete : Covered exteriorArea :=
  ((((checked0.join checked1).join (checked2.join (checked3.join checked4))).join ((checked5.join (checked6.join checked7)).join (checked8.join (checked9.join checked10)))).join (((checked11.join checked12).join (checked13.join (checked14.join checked15))).join ((checked16.join (checked17.join checked18)).join (checked19.join (checked20.join checked21)))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,4⟩ ⟨1,3,1⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,4⟩ ⟨1,3,1⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1965

namespace Seven.GateStar.Bank

theorem r014131211 : AllLabels ⟨0,1,4⟩ ⟨1,3,1⟩ ⟨2,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs014N.fits Hubs131F.fits Hubs211F.fits Hubs014N.sound Hubs131F.sound Hubs211F.sound false 2 Joint.F1965.selected Joint.F1965.complete

end Seven.GateStar.Bank
