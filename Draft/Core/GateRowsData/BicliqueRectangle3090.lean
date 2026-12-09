module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle3090Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle3090Joint1
public import Draft.Core.GateRowsData.BicliqueRectangle3090Joint2
public import Draft.Core.GateRowsData.Hubs134NSound
public import Draft.Core.GateRowsData.Hubs344FSound
public import Draft.Core.GateRowsData.Hubs451FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F3090

def exteriorArea : Nat := ((((area0 ||| (area1 ||| area2)) ||| ((area3 ||| area4) ||| (area5 ||| area6))) ||| ((area7 ||| (area8 ||| area9)) ||| ((area10 ||| area11) ||| (area12 ||| area13)))) ||| (((area14 ||| (area15 ||| area16)) ||| ((area17 ||| area18) ||| (area19 ||| area20))) ||| (((area21 ||| area22) ||| (area23 ||| area24)) ||| ((area25 ||| area26) ||| (area27 ||| area28)))))

theorem complete : Covered exteriorArea :=
  ((((checked0.join (checked1.join checked2)).join ((checked3.join checked4).join (checked5.join checked6))).join ((checked7.join (checked8.join checked9)).join ((checked10.join checked11).join (checked12.join checked13)))).join (((checked14.join (checked15.join checked16)).join ((checked17.join checked18).join (checked19.join checked20))).join (((checked21.join checked22).join (checked23.join checked24)).join ((checked25.join checked26).join (checked27.join checked28)))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,3,4⟩ ⟨3,4,4⟩ false 2 &&& exteriorArea = Palette.area ⟨1,3,4⟩ ⟨3,4,4⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3090

namespace Seven.GateStar.Bank

theorem r134344451 : AllLabels ⟨1,3,4⟩ ⟨3,4,4⟩ ⟨4,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs134N.fits Hubs344F.fits Hubs451F.fits Hubs134N.sound Hubs344F.sound Hubs451F.sound false 2 Joint.F3090.selected Joint.F3090.complete

end Seven.GateStar.Bank
