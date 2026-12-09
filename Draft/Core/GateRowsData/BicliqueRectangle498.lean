module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle498Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle498Joint1
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs240FSound
public import Draft.Core.GateRowsData.Hubs421FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F498

def exteriorArea : Nat := (((area0 ||| (area1 ||| area2)) ||| ((area3 ||| area4) ||| (area5 ||| area6))) ||| ((area7 ||| (area8 ||| area9)) ||| ((area10 ||| area11) ||| (area12 ||| area13))))

theorem complete : Covered exteriorArea :=
  (((checked0.join (checked1.join checked2)).join ((checked3.join checked4).join (checked5.join checked6))).join ((checked7.join (checked8.join checked9)).join ((checked10.join checked11).join (checked12.join checked13))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨2,4,0⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨2,4,0⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F498

namespace Seven.GateStar.Bank

theorem r001240421 : AllLabels ⟨0,0,1⟩ ⟨2,4,0⟩ ⟨4,2,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs240F.fits Hubs421F.fits Hubs001N.sound Hubs240F.sound Hubs421F.sound true 0 Joint.F498.selected Joint.F498.complete

end Seven.GateStar.Bank
