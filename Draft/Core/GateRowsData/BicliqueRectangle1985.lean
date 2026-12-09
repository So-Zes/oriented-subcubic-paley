module

public import Draft.Core.GateRowsData.BicliqueRectangle1985Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle1985Joint1
public import Draft.Core.GateRowsData.Hubs014NSound
public import Draft.Core.GateRowsData.Hubs120FSound
public import Draft.Core.GateRowsData.Hubs302FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F1985

theorem complete : Covered (mask 1372) := by
  have covers : ((((area0 ||| area1) ||| (area2 ||| area3)) ||| ((area4 ||| area5) ||| (area6 ||| area7))) ||| (((area8 ||| area9) ||| (area10 ||| area11)) ||| ((area12 ||| area13) ||| (area14 ||| (area15 ||| area16))))) = mask 1372 := by decide +kernel
  exact covers ▸ ((((checked0.join checked1).join (checked2.join checked3)).join ((checked4.join checked5).join (checked6.join checked7))).join (((checked8.join checked9).join (checked10.join checked11)).join ((checked12.join checked13).join (checked14.join (checked15.join checked16)))))

end Seven.GateStar.Joint.F1985

namespace Seven.GateStar.Bank

theorem r014302120 : AllLabels ⟨0,1,4⟩ ⟨3,0,2⟩ ⟨1,2,0⟩ :=
  Masks.labels Hubs014N.fits Hubs302F.fits Hubs120F.fits Hubs014N.sound Hubs302F.sound Hubs120F.sound Joint.F1985.complete.read

end Seven.GateStar.Bank
