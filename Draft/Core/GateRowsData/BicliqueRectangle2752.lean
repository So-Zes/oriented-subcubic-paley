module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle2752Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle2752Joint1
public import Draft.Core.GateRowsData.Hubs044NSound
public import Draft.Core.GateRowsData.Hubs444FSound
public import Draft.Core.GateRowsData.Hubs504FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F2752

def exteriorArea : Nat := ((((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) ||| ((area5 ||| area6) ||| (area7 ||| (area8 ||| area9)))) ||| (((area10 ||| area11) ||| (area12 ||| (area13 ||| area14))) ||| ((area15 ||| area16) ||| (area17 ||| (area18 ||| area19)))))

theorem complete : Covered exteriorArea :=
  ((((checked0.join checked1).join (checked2.join (checked3.join checked4))).join ((checked5.join checked6).join (checked7.join (checked8.join checked9)))).join (((checked10.join checked11).join (checked12.join (checked13.join checked14))).join ((checked15.join checked16).join (checked17.join (checked18.join checked19)))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,4,4⟩ ⟨5,0,4⟩ false 2 &&& exteriorArea = Palette.area ⟨0,4,4⟩ ⟨5,0,4⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2752

namespace Seven.GateStar.Bank

theorem r044504444 : AllLabels ⟨0,4,4⟩ ⟨5,0,4⟩ ⟨4,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs044N.fits Hubs504F.fits Hubs444F.fits Hubs044N.sound Hubs504F.sound Hubs444F.sound false 2 Joint.F2752.selected Joint.F2752.complete

end Seven.GateStar.Bank
