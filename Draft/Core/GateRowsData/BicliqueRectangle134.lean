module

public import Draft.Core.GateRowsData.BicliqueRectangle134Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle134Joint1
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs044FSound
public import Draft.Core.GateRowsData.Hubs142FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F134

theorem complete : Covered (mask 392) := by
  have covers : (((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5))) ||| ((area6 ||| (area7 ||| area8)) ||| ((area9 ||| area10) ||| (area11 ||| area12)))) = mask 392 := by decide +kernel
  exact covers ▸ (((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5))).join ((checked6.join (checked7.join checked8)).join ((checked9.join checked10).join (checked11.join checked12))))

end Seven.GateStar.Joint.F134

namespace Seven.GateStar.Bank

theorem r001044142 : AllLabels ⟨0,0,1⟩ ⟨0,4,4⟩ ⟨1,4,2⟩ :=
  Masks.labels Hubs001N.fits Hubs044F.fits Hubs142F.fits Hubs001N.sound Hubs044F.sound Hubs142F.sound Joint.F134.complete.read

end Seven.GateStar.Bank
