module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle2723Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle2723Joint1
public import Draft.Core.GateRowsData.Hubs044NSound
public import Draft.Core.GateRowsData.Hubs404FSound
public import Draft.Core.GateRowsData.Hubs553FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F2723

def exteriorArea : Nat := ((((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) ||| ((area5 ||| (area6 ||| area7)) ||| (area8 ||| (area9 ||| area10)))) ||| (((area11 ||| area12) ||| (area13 ||| (area14 ||| area15))) ||| ((area16 ||| (area17 ||| area18)) ||| (area19 ||| (area20 ||| area21)))))

theorem complete : Covered exteriorArea :=
  ((((checked0.join checked1).join (checked2.join (checked3.join checked4))).join ((checked5.join (checked6.join checked7)).join (checked8.join (checked9.join checked10)))).join (((checked11.join checked12).join (checked13.join (checked14.join checked15))).join ((checked16.join (checked17.join checked18)).join (checked19.join (checked20.join checked21)))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,4,4⟩ ⟨4,0,4⟩ false 2 &&& exteriorArea = Palette.area ⟨0,4,4⟩ ⟨4,0,4⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2723

namespace Seven.GateStar.Bank

theorem r044404553 : AllLabels ⟨0,4,4⟩ ⟨4,0,4⟩ ⟨5,5,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs044N.fits Hubs404F.fits Hubs553F.fits Hubs044N.sound Hubs404F.sound Hubs553F.sound false 2 Joint.F2723.selected Joint.F2723.complete

end Seven.GateStar.Bank
