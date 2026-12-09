module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle800Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle800Joint1
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs140FSound
public import Draft.Core.GateRowsData.Hubs412FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F800

def exteriorArea : Nat := (((area0 ||| (area1 ||| area2)) ||| ((area3 ||| area4) ||| (area5 ||| area6))) ||| ((area7 ||| (area8 ||| area9)) ||| ((area10 ||| area11) ||| (area12 ||| area13))))

theorem complete : Covered exteriorArea :=
  (((checked0.join (checked1.join checked2)).join ((checked3.join checked4).join (checked5.join checked6))).join ((checked7.join (checked8.join checked9)).join ((checked10.join checked11).join (checked12.join checked13))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨1,4,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨1,4,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F800

namespace Seven.GateStar.Bank

theorem r002140412 : AllLabels ⟨0,0,2⟩ ⟨1,4,0⟩ ⟨4,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs140F.fits Hubs412F.fits Hubs002N.sound Hubs140F.sound Hubs412F.sound false 2 Joint.F800.selected Joint.F800.complete

end Seven.GateStar.Bank
