module

public import Draft.Core.GateRowsData.BicliqueRectangle3208Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle3208Joint1
public import Draft.Core.GateRowsData.Hubs145NSound
public import Draft.Core.GateRowsData.Hubs333FSound
public import Draft.Core.GateRowsData.Hubs442FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F3208

theorem complete : Covered (mask 1372) := by
  have covers : ((((area0 ||| area1) ||| (area2 ||| area3)) ||| ((area4 ||| area5) ||| (area6 ||| (area7 ||| area8)))) ||| (((area9 ||| area10) ||| (area11 ||| (area12 ||| area13))) ||| ((area14 ||| area15) ||| (area16 ||| (area17 ||| area18))))) = mask 1372 := by decide +kernel
  exact covers ▸ ((((checked0.join checked1).join (checked2.join checked3)).join ((checked4.join checked5).join (checked6.join (checked7.join checked8)))).join (((checked9.join checked10).join (checked11.join (checked12.join checked13))).join ((checked14.join checked15).join (checked16.join (checked17.join checked18)))))

end Seven.GateStar.Joint.F3208

namespace Seven.GateStar.Bank

theorem r145333442 : AllLabels ⟨1,4,5⟩ ⟨3,3,3⟩ ⟨4,4,2⟩ :=
  Masks.labels Hubs145N.fits Hubs333F.fits Hubs442F.fits Hubs145N.sound Hubs333F.sound Hubs442F.sound Joint.F3208.complete.read

end Seven.GateStar.Bank
