module

public import Draft.Core.GateRowsData.BicliqueRectangle1141Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle1141Joint1
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs023FSound
public import Draft.Core.GateRowsData.Hubs234FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F1141

theorem complete : Covered (mask 1372) := by
  have covers : ((((area0 ||| area1) ||| (area2 ||| area3)) ||| ((area4 ||| area5) ||| (area6 ||| (area7 ||| area8)))) ||| (((area9 ||| area10) ||| (area11 ||| area12)) ||| ((area13 ||| area14) ||| (area15 ||| (area16 ||| area17))))) = mask 1372 := by decide +kernel
  exact covers ▸ ((((checked0.join checked1).join (checked2.join checked3)).join ((checked4.join checked5).join (checked6.join (checked7.join checked8)))).join (((checked9.join checked10).join (checked11.join checked12)).join ((checked13.join checked14).join (checked15.join (checked16.join checked17)))))

end Seven.GateStar.Joint.F1141

namespace Seven.GateStar.Bank

theorem r011023234 : AllLabels ⟨0,1,1⟩ ⟨0,2,3⟩ ⟨2,3,4⟩ :=
  Masks.labels Hubs011N.fits Hubs023F.fits Hubs234F.fits Hubs011N.sound Hubs023F.sound Hubs234F.sound Joint.F1141.complete.read

end Seven.GateStar.Bank
