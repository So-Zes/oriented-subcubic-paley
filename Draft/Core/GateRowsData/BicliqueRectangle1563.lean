module

public import Draft.Core.GateRowsData.BicliqueRectangle1563Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle1563Joint1
public import Draft.Core.GateRowsData.BicliqueRectangle1563Joint2
public import Draft.Core.GateRowsData.BicliqueRectangle1563Joint3
public import Draft.Core.GateRowsData.Hubs012NSound
public import Draft.Core.GateRowsData.Hubs131FSound
public import Draft.Core.GateRowsData.Hubs420FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F1563

theorem complete : Covered (mask 19208) := by
  have covers : (((((area0 ||| (area1 ||| area2)) ||| ((area3 ||| area4) ||| (area5 ||| area6))) ||| (((area7 ||| area8) ||| (area9 ||| area10)) ||| ((area11 ||| area12) ||| (area13 ||| area14)))) ||| ((((area15 ||| area16) ||| (area17 ||| area18)) ||| ((area19 ||| area20) ||| (area21 ||| area22))) ||| (((area23 ||| area24) ||| (area25 ||| area26)) ||| ((area27 ||| area28) ||| (area29 ||| area30))))) ||| (((((area31 ||| area32) ||| (area33 ||| area34)) ||| ((area35 ||| area36) ||| (area37 ||| area38))) ||| (((area39 ||| area40) ||| (area41 ||| area42)) ||| ((area43 ||| area44) ||| (area45 ||| area46)))) ||| ((((area47 ||| area48) ||| (area49 ||| area50)) ||| ((area51 ||| area52) ||| (area53 ||| area54))) ||| (((area55 ||| area56) ||| (area57 ||| area58)) ||| ((area59 ||| area60) ||| (area61 ||| area62)))))) = mask 19208 := by decide +kernel
  exact covers ▸ (((((checked0.join (checked1.join checked2)).join ((checked3.join checked4).join (checked5.join checked6))).join (((checked7.join checked8).join (checked9.join checked10)).join ((checked11.join checked12).join (checked13.join checked14)))).join ((((checked15.join checked16).join (checked17.join checked18)).join ((checked19.join checked20).join (checked21.join checked22))).join (((checked23.join checked24).join (checked25.join checked26)).join ((checked27.join checked28).join (checked29.join checked30))))).join (((((checked31.join checked32).join (checked33.join checked34)).join ((checked35.join checked36).join (checked37.join checked38))).join (((checked39.join checked40).join (checked41.join checked42)).join ((checked43.join checked44).join (checked45.join checked46)))).join ((((checked47.join checked48).join (checked49.join checked50)).join ((checked51.join checked52).join (checked53.join checked54))).join (((checked55.join checked56).join (checked57.join checked58)).join ((checked59.join checked60).join (checked61.join checked62))))))

end Seven.GateStar.Joint.F1563

namespace Seven.GateStar.Bank

theorem r012131420 : AllLabels ⟨0,1,2⟩ ⟨1,3,1⟩ ⟨4,2,0⟩ :=
  Masks.labels Hubs012N.fits Hubs131F.fits Hubs420F.fits Hubs012N.sound Hubs131F.sound Hubs420F.sound Joint.F1563.complete.read

end Seven.GateStar.Bank
