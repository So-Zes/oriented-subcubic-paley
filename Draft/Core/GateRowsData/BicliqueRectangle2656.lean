module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle2656Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle2656Joint1
public import Draft.Core.GateRowsData.Hubs035NSound
public import Draft.Core.GateRowsData.Hubs440FSound
public import Draft.Core.GateRowsData.Hubs445FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F2656

def exteriorArea : Nat := (((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5))) ||| ((area6 ||| (area7 ||| area8)) ||| ((area9 ||| area10) ||| (area11 ||| area12))))

theorem complete : Covered exteriorArea :=
  (((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5))).join ((checked6.join (checked7.join checked8)).join ((checked9.join checked10).join (checked11.join checked12))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,5⟩ ⟨4,4,0⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,5⟩ ⟨4,4,0⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2656

namespace Seven.GateStar.Bank

theorem r035440445 : AllLabels ⟨0,3,5⟩ ⟨4,4,0⟩ ⟨4,4,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs035N.fits Hubs440F.fits Hubs445F.fits Hubs035N.sound Hubs440F.sound Hubs445F.sound true 0 Joint.F2656.selected Joint.F2656.complete

end Seven.GateStar.Bank
