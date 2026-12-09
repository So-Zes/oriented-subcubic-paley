module

public import Draft.Core.GateRowsData.BicliqueRectangle74Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle74Joint1
public import Draft.Core.GateRowsData.BicliqueRectangle74Joint2
public import Draft.Core.GateRowsData.BicliqueRectangle74Joint3
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs024FSound
public import Draft.Core.GateRowsData.Hubs142FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F74

theorem complete : Covered (mask 1372) := by
  have covers : (((((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) ||| ((area5 ||| area6) ||| (area7 ||| (area8 ||| area9)))) ||| (((area10 ||| area11) ||| (area12 ||| (area13 ||| area14))) ||| ((area15 ||| (area16 ||| area17)) ||| (area18 ||| (area19 ||| area20))))) ||| ((((area21 ||| area22) ||| (area23 ||| (area24 ||| area25))) ||| ((area26 ||| area27) ||| (area28 ||| (area29 ||| area30)))) ||| (((area31 ||| area32) ||| (area33 ||| (area34 ||| area35))) ||| ((area36 ||| (area37 ||| area38)) ||| (area39 ||| (area40 ||| area41)))))) = mask 1372 := by decide +kernel
  exact covers ▸ (((((checked0.join checked1).join (checked2.join (checked3.join checked4))).join ((checked5.join checked6).join (checked7.join (checked8.join checked9)))).join (((checked10.join checked11).join (checked12.join (checked13.join checked14))).join ((checked15.join (checked16.join checked17)).join (checked18.join (checked19.join checked20))))).join ((((checked21.join checked22).join (checked23.join (checked24.join checked25))).join ((checked26.join checked27).join (checked28.join (checked29.join checked30)))).join (((checked31.join checked32).join (checked33.join (checked34.join checked35))).join ((checked36.join (checked37.join checked38)).join (checked39.join (checked40.join checked41))))))

end Seven.GateStar.Joint.F74

namespace Seven.GateStar.Bank

theorem r001024142 : AllLabels ⟨0,0,1⟩ ⟨0,2,4⟩ ⟨1,4,2⟩ :=
  Masks.labels Hubs001N.fits Hubs024F.fits Hubs142F.fits Hubs001N.sound Hubs024F.sound Hubs142F.sound Joint.F74.complete.read

end Seven.GateStar.Bank
