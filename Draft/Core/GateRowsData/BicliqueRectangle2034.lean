module

public import Draft.Core.GateRowsData.BicliqueRectangle2034Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle2034Joint1
public import Draft.Core.GateRowsData.Hubs014NSound
public import Draft.Core.GateRowsData.Hubs210FSound
public import Draft.Core.GateRowsData.Hubs404FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F2034

theorem complete : Covered (mask 5488) := by
  have covers : ((((area0 ||| (area1 ||| area2)) ||| ((area3 ||| area4) ||| (area5 ||| area6))) ||| ((area7 ||| (area8 ||| area9)) ||| ((area10 ||| area11) ||| (area12 ||| area13)))) ||| (((area14 ||| (area15 ||| area16)) ||| ((area17 ||| area18) ||| (area19 ||| area20))) ||| ((area21 ||| (area22 ||| area23)) ||| ((area24 ||| area25) ||| (area26 ||| area27))))) = mask 5488 := by decide +kernel
  exact covers ▸ ((((checked0.join (checked1.join checked2)).join ((checked3.join checked4).join (checked5.join checked6))).join ((checked7.join (checked8.join checked9)).join ((checked10.join checked11).join (checked12.join checked13)))).join (((checked14.join (checked15.join checked16)).join ((checked17.join checked18).join (checked19.join checked20))).join ((checked21.join (checked22.join checked23)).join ((checked24.join checked25).join (checked26.join checked27)))))

end Seven.GateStar.Joint.F2034

namespace Seven.GateStar.Bank

theorem r014404210 : AllLabels ⟨0,1,4⟩ ⟨4,0,4⟩ ⟨2,1,0⟩ :=
  Masks.labels Hubs014N.fits Hubs404F.fits Hubs210F.fits Hubs014N.sound Hubs404F.sound Hubs210F.sound Joint.F2034.complete.read

end Seven.GateStar.Bank
