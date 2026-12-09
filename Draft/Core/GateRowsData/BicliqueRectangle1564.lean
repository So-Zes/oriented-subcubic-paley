module

public import Draft.Core.GateRowsData.BicliqueRectangle1564Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle1564Joint1
public import Draft.Core.GateRowsData.Hubs012NSound
public import Draft.Core.GateRowsData.Hubs131FSound
public import Draft.Core.GateRowsData.Hubs510FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F1564

theorem complete : Covered (mask 19208) := by
  have covers : ((((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5))) ||| ((area6 ||| (area7 ||| area8)) ||| ((area9 ||| area10) ||| (area11 ||| area12)))) ||| (((area13 ||| (area14 ||| area15)) ||| ((area16 ||| area17) ||| (area18 ||| area19))) ||| ((area20 ||| (area21 ||| area22)) ||| ((area23 ||| area24) ||| (area25 ||| area26))))) = mask 19208 := by decide +kernel
  exact covers ▸ ((((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5))).join ((checked6.join (checked7.join checked8)).join ((checked9.join checked10).join (checked11.join checked12)))).join (((checked13.join (checked14.join checked15)).join ((checked16.join checked17).join (checked18.join checked19))).join ((checked20.join (checked21.join checked22)).join ((checked23.join checked24).join (checked25.join checked26)))))

end Seven.GateStar.Joint.F1564

namespace Seven.GateStar.Bank

theorem r012131510 : AllLabels ⟨0,1,2⟩ ⟨1,3,1⟩ ⟨5,1,0⟩ :=
  Masks.labels Hubs012N.fits Hubs131F.fits Hubs510F.fits Hubs012N.sound Hubs131F.sound Hubs510F.sound Joint.F1564.complete.read

end Seven.GateStar.Bank
