module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle377Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle377Joint1
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs140FSound
public import Draft.Core.GateRowsData.Hubs512FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F377

def exteriorArea : Nat := (((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) ||| ((area5 ||| area6) ||| (area7 ||| (area8 ||| area9))))

theorem complete : Covered exteriorArea :=
  (((checked0.join checked1).join (checked2.join (checked3.join checked4))).join ((checked5.join checked6).join (checked7.join (checked8.join checked9))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F377

namespace Seven.GateStar.Bank

theorem r001140512 : AllLabels ⟨0,0,1⟩ ⟨1,4,0⟩ ⟨5,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs140F.fits Hubs512F.fits Hubs001N.sound Hubs140F.sound Hubs512F.sound true 0 Joint.F377.selected Joint.F377.complete

end Seven.GateStar.Bank
