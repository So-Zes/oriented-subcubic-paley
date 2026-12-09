module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle2719Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle2719Joint1
public import Draft.Core.GateRowsData.BicliqueRectangle2719Joint2
public import Draft.Core.GateRowsData.Hubs044NSound
public import Draft.Core.GateRowsData.Hubs344FSound
public import Draft.Core.GateRowsData.Hubs514FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F2719

def exteriorArea : Nat := (((((area0 ||| area1) ||| (area2 ||| area3)) ||| ((area4 ||| area5) ||| (area6 ||| area7))) ||| (((area8 ||| area9) ||| (area10 ||| area11)) ||| ((area12 ||| area13) ||| (area14 ||| (area15 ||| area16))))) ||| ((((area17 ||| area18) ||| (area19 ||| area20)) ||| ((area21 ||| area22) ||| (area23 ||| (area24 ||| area25)))) ||| (((area26 ||| area27) ||| (area28 ||| area29)) ||| ((area30 ||| area31) ||| (area32 ||| (area33 ||| area34))))))

theorem complete : Covered exteriorArea :=
  (((((checked0.join checked1).join (checked2.join checked3)).join ((checked4.join checked5).join (checked6.join checked7))).join (((checked8.join checked9).join (checked10.join checked11)).join ((checked12.join checked13).join (checked14.join (checked15.join checked16))))).join ((((checked17.join checked18).join (checked19.join checked20)).join ((checked21.join checked22).join (checked23.join (checked24.join checked25)))).join (((checked26.join checked27).join (checked28.join checked29)).join ((checked30.join checked31).join (checked32.join (checked33.join checked34))))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,4,4⟩ ⟨3,4,4⟩ true 1 &&& exteriorArea = Palette.area ⟨0,4,4⟩ ⟨3,4,4⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2719

namespace Seven.GateStar.Bank

theorem r044344514 : AllLabels ⟨0,4,4⟩ ⟨3,4,4⟩ ⟨5,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs044N.fits Hubs344F.fits Hubs514F.fits Hubs044N.sound Hubs344F.sound Hubs514F.sound true 1 Joint.F2719.selected Joint.F2719.complete

end Seven.GateStar.Bank
