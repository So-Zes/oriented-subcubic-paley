module

public import Draft.Core.GateRowsData.BicliqueRectangle293Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle293Joint1
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs131FSound
public import Draft.Core.GateRowsData.Hubs442FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F293

theorem complete : Covered (mask 392) := by
  have covers : (((area0 ||| (area1 ||| area2)) ||| ((area3 ||| area4) ||| (area5 ||| area6))) ||| ((area7 ||| (area8 ||| area9)) ||| ((area10 ||| area11) ||| (area12 ||| area13)))) = mask 392 := by decide +kernel
  exact covers ▸ (((checked0.join (checked1.join checked2)).join ((checked3.join checked4).join (checked5.join checked6))).join ((checked7.join (checked8.join checked9)).join ((checked10.join checked11).join (checked12.join checked13))))

end Seven.GateStar.Joint.F293

namespace Seven.GateStar.Bank

theorem r001131442 : AllLabels ⟨0,0,1⟩ ⟨1,3,1⟩ ⟨4,4,2⟩ :=
  Masks.labels Hubs001N.fits Hubs131F.fits Hubs442F.fits Hubs001N.sound Hubs131F.sound Hubs442F.sound Joint.F293.complete.read

end Seven.GateStar.Bank
