module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle2127Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle2127Joint1
public import Draft.Core.GateRowsData.Hubs022NSound
public import Draft.Core.GateRowsData.Hubs203FSound
public import Draft.Core.GateRowsData.Hubs322FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F2127

def exteriorArea : Nat := ((((area0 ||| (area1 ||| area2)) ||| ((area3 ||| area4) ||| (area5 ||| area6))) ||| ((area7 ||| (area8 ||| area9)) ||| ((area10 ||| area11) ||| (area12 ||| area13)))) ||| (((area14 ||| (area15 ||| area16)) ||| ((area17 ||| area18) ||| (area19 ||| area20))) ||| (((area21 ||| area22) ||| (area23 ||| area24)) ||| ((area25 ||| area26) ||| (area27 ||| area28)))))

theorem complete : Covered exteriorArea :=
  ((((checked0.join (checked1.join checked2)).join ((checked3.join checked4).join (checked5.join checked6))).join ((checked7.join (checked8.join checked9)).join ((checked10.join checked11).join (checked12.join checked13)))).join (((checked14.join (checked15.join checked16)).join ((checked17.join checked18).join (checked19.join checked20))).join (((checked21.join checked22).join (checked23.join checked24)).join ((checked25.join checked26).join (checked27.join checked28)))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,2⟩ ⟨2,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,2,2⟩ ⟨2,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2127

namespace Seven.GateStar.Bank

theorem r022203322 : AllLabels ⟨0,2,2⟩ ⟨2,0,3⟩ ⟨3,2,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs022N.fits Hubs203F.fits Hubs322F.fits Hubs022N.sound Hubs203F.sound Hubs322F.sound false 2 Joint.F2127.selected Joint.F2127.complete

end Seven.GateStar.Bank
