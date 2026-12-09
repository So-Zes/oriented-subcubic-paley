module

public import Draft.Core.GateRowsData.BicliqueRectangle1391Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle1391Joint1
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs401FSound
public import Draft.Core.GateRowsData.Hubs440FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F1391

theorem complete : Covered (mask 5488) := by
  have covers : ((((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) ||| ((area5 ||| area6) ||| (area7 ||| (area8 ||| area9)))) ||| (((area10 ||| area11) ||| (area12 ||| (area13 ||| area14))) ||| ((area15 ||| area16) ||| (area17 ||| (area18 ||| area19))))) = mask 5488 := by decide +kernel
  exact covers ▸ ((((checked0.join checked1).join (checked2.join (checked3.join checked4))).join ((checked5.join checked6).join (checked7.join (checked8.join checked9)))).join (((checked10.join checked11).join (checked12.join (checked13.join checked14))).join ((checked15.join checked16).join (checked17.join (checked18.join checked19)))))

end Seven.GateStar.Joint.F1391

namespace Seven.GateStar.Bank

theorem r011401440 : AllLabels ⟨0,1,1⟩ ⟨4,0,1⟩ ⟨4,4,0⟩ :=
  Masks.labels Hubs011N.fits Hubs401F.fits Hubs440F.fits Hubs011N.sound Hubs401F.sound Hubs440F.sound Joint.F1391.complete.read

end Seven.GateStar.Bank
