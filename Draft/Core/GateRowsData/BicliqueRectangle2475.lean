module

public import Draft.Core.GateRowsData.BicliqueRectangle2475Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle2475Joint1
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs142FSound
public import Draft.Core.GateRowsData.Hubs443FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F2475

theorem complete : Covered (mask 392) := by
  have covers : (((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5))) ||| ((area6 ||| (area7 ||| area8)) ||| ((area9 ||| area10) ||| (area11 ||| area12)))) = mask 392 := by decide +kernel
  exact covers ▸ (((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5))).join ((checked6.join (checked7.join checked8)).join ((checked9.join checked10).join (checked11.join checked12))))

end Seven.GateStar.Joint.F2475

namespace Seven.GateStar.Bank

theorem r034443142 : AllLabels ⟨0,3,4⟩ ⟨4,4,3⟩ ⟨1,4,2⟩ :=
  Masks.labels Hubs034N.fits Hubs443F.fits Hubs142F.fits Hubs034N.sound Hubs443F.sound Hubs142F.sound Joint.F2475.complete.read

end Seven.GateStar.Bank
