module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle1250Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle1250Joint1
public import Draft.Core.GateRowsData.BicliqueRectangle1250Joint2
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs113FSound
public import Draft.Core.GateRowsData.Hubs412FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F1250

def exteriorArea : Nat := ((((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5))) ||| ((area6 ||| (area7 ||| area8)) ||| (area9 ||| (area10 ||| area11)))) ||| (((area12 ||| (area13 ||| area14)) ||| (area15 ||| (area16 ||| area17))) ||| ((area18 ||| (area19 ||| area20)) ||| ((area21 ||| area22) ||| (area23 ||| area24)))))

theorem complete : Covered exteriorArea :=
  ((((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5))).join ((checked6.join (checked7.join checked8)).join (checked9.join (checked10.join checked11)))).join (((checked12.join (checked13.join checked14)).join (checked15.join (checked16.join checked17))).join ((checked18.join (checked19.join checked20)).join ((checked21.join checked22).join (checked23.join checked24)))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,1⟩ ⟨1,1,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,1⟩ ⟨1,1,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1250

namespace Seven.GateStar.Bank

theorem r011113412 : AllLabels ⟨0,1,1⟩ ⟨1,1,3⟩ ⟨4,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs011N.fits Hubs113F.fits Hubs412F.fits Hubs011N.sound Hubs113F.sound Hubs412F.sound false 2 Joint.F1250.selected Joint.F1250.complete

end Seven.GateStar.Bank
