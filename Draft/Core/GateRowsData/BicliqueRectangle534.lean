module

public import Draft.Core.GateRowsData.BicliqueRectangle534Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle534Joint1
public import Draft.Core.GateRowsData.BicliqueRectangle534Joint2
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs142FSound
public import Draft.Core.GateRowsData.Hubs440FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F534

theorem complete : Covered (mask 392) := by
  have covers : (((area0 ||| (area1 ||| area2)) ||| ((area3 ||| area4) ||| (area5 ||| area6))) ||| (((area7 ||| area8) ||| (area9 ||| area10)) ||| ((area11 ||| area12) ||| (area13 ||| area14)))) = mask 392 := by decide +kernel
  intro x y z hx hy hz bit
  rw [← covers] at bit
  exact (Masks.Claim.join (D := ⟨2,196,9604⟩) (T := table) (a := ((area0 ||| (area1 ||| area2)) ||| ((area3 ||| area4) ||| (area5 ||| area6)))) (b := (((area7 ||| area8) ||| (area9 ||| area10)) ||| ((area11 ||| area12) ||| (area13 ||| area14)))) (Masks.Claim.join (D := ⟨2,196,9604⟩) (T := table) (a := (area0 ||| (area1 ||| area2))) (b := ((area3 ||| area4) ||| (area5 ||| area6))) (Masks.Claim.join (D := ⟨2,196,9604⟩) (T := table) (a := area0) (b := (area1 ||| area2)) @checked0 (Masks.Claim.join (D := ⟨2,196,9604⟩) (T := table) (a := area1) (b := area2) @checked1 @checked2)) (Masks.Claim.join (D := ⟨2,196,9604⟩) (T := table) (a := (area3 ||| area4)) (b := (area5 ||| area6)) (Masks.Claim.join (D := ⟨2,196,9604⟩) (T := table) (a := area3) (b := area4) @checked3 @checked4) (Masks.Claim.join (D := ⟨2,196,9604⟩) (T := table) (a := area5) (b := area6) @checked5 @checked6))) (Masks.Claim.join (D := ⟨2,196,9604⟩) (T := table) (a := ((area7 ||| area8) ||| (area9 ||| area10))) (b := ((area11 ||| area12) ||| (area13 ||| area14))) (Masks.Claim.join (D := ⟨2,196,9604⟩) (T := table) (a := (area7 ||| area8)) (b := (area9 ||| area10)) (Masks.Claim.join (D := ⟨2,196,9604⟩) (T := table) (a := area7) (b := area8) @checked7 @checked8) (Masks.Claim.join (D := ⟨2,196,9604⟩) (T := table) (a := area9) (b := area10) @checked9 @checked10)) (Masks.Claim.join (D := ⟨2,196,9604⟩) (T := table) (a := (area11 ||| area12)) (b := (area13 ||| area14)) (Masks.Claim.join (D := ⟨2,196,9604⟩) (T := table) (a := area11) (b := area12) @checked11 @checked12) (Masks.Claim.join (D := ⟨2,196,9604⟩) (T := table) (a := area13) (b := area14) @checked13 @checked14)))) hx hy hz bit

end Seven.GateStar.Joint.F534

namespace Seven.GateStar.Bank

theorem r001440142 : AllLabels ⟨0,0,1⟩ ⟨4,4,0⟩ ⟨1,4,2⟩ :=
  Masks.labels Hubs001N.fits Hubs440F.fits Hubs142F.fits Hubs001N.sound Hubs440F.sound Hubs142F.sound Joint.F534.complete

end Seven.GateStar.Bank
