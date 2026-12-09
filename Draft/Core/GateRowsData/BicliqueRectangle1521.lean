module

public import Draft.Core.GateRowsData.BicliqueRectangle1521Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle1521Joint1
public import Draft.Core.GateRowsData.Hubs012NSound
public import Draft.Core.GateRowsData.Hubs103FSound
public import Draft.Core.GateRowsData.Hubs234FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F1521

theorem complete : Covered (mask 1372) := by
  have covers : ((((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) ||| ((area5 ||| (area6 ||| area7)) ||| (area8 ||| (area9 ||| area10)))) ||| (((area11 ||| (area12 ||| area13)) ||| (area14 ||| (area15 ||| area16))) ||| ((area17 ||| (area18 ||| area19)) ||| (area20 ||| (area21 ||| area22))))) = mask 1372 := by decide +kernel
  exact covers ▸ ((((checked0.join checked1).join (checked2.join (checked3.join checked4))).join ((checked5.join (checked6.join checked7)).join (checked8.join (checked9.join checked10)))).join (((checked11.join (checked12.join checked13)).join (checked14.join (checked15.join checked16))).join ((checked17.join (checked18.join checked19)).join (checked20.join (checked21.join checked22)))))

end Seven.GateStar.Joint.F1521

namespace Seven.GateStar.Bank

theorem r012103234 : AllLabels ⟨0,1,2⟩ ⟨1,0,3⟩ ⟨2,3,4⟩ :=
  Masks.labels Hubs012N.fits Hubs103F.fits Hubs234F.fits Hubs012N.sound Hubs103F.sound Hubs234F.sound Joint.F1521.complete.read

end Seven.GateStar.Bank
