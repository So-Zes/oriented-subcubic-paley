module

public import Draft.Core.GateRowsData.BicliqueRectangle815Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle815Joint1
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs143FSound
public import Draft.Core.GateRowsData.Hubs240FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F815

theorem complete : Covered (mask 1372) := by
  have covers : ((((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) ||| ((area5 ||| area6) ||| (area7 ||| (area8 ||| area9)))) ||| (((area10 ||| area11) ||| (area12 ||| (area13 ||| area14))) ||| ((area15 ||| (area16 ||| area17)) ||| (area18 ||| (area19 ||| area20))))) = mask 1372 := by decide +kernel
  exact covers ▸ ((((checked0.join checked1).join (checked2.join (checked3.join checked4))).join ((checked5.join checked6).join (checked7.join (checked8.join checked9)))).join (((checked10.join checked11).join (checked12.join (checked13.join checked14))).join ((checked15.join (checked16.join checked17)).join (checked18.join (checked19.join checked20)))))

end Seven.GateStar.Joint.F815

namespace Seven.GateStar.Bank

theorem r002143240 : AllLabels ⟨0,0,2⟩ ⟨1,4,3⟩ ⟨2,4,0⟩ :=
  Masks.labels Hubs002N.fits Hubs143F.fits Hubs240F.fits Hubs002N.sound Hubs143F.sound Hubs240F.sound Joint.F815.complete.read

end Seven.GateStar.Bank
