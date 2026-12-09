module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs413FSound
public import Draft.Core.GateRowsData.Hubs445FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1893

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs413F.chart Hubs445F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6ab3670288b00d, 0x600f05726ce01f, 0x6ab1b79b88e24c, 0x3528daa4ec38,
   0x3548c38cea3e, 0x632f0571c03e1e, 0x632e3489107e06, 0x6ab1971364781b,
   0x646e35babcea5a, 0x3528f38d5475, 0x6a51c8ab80e20d, 0x35071aa8ea3e]

def area0 : Nat := 0x3e8c3895e47f87be27fabf6ae78bb68e72d7eaefab7eacfab3eac3895e47785be27fabfeae78bb68efaf7eaffab7eacfa9

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6a8e257214e226, 0x6a51b3a8e06027, 0x6ab1972b88e014, 0x6a4f8702a4b057,
   0x638a63897c981f, 0x35470ab87c03, 0x31c719c47005, 0x64b1971244f414,
   0x6ab1c702a5461b]

def area1 : Nat := 0x4420c03c22ab8afe19001600928aca2eb8eeb3ec4360392010008c03c22ab8a820d001000120aca2cb09220ec030000203

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨4,1,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨4,1,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F1893

namespace Seven.GateStar.Bank

theorem r013413445 : AllLabels ⟨0,1,3⟩ ⟨4,1,3⟩ ⟨4,4,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs413F.fits Hubs445F.fits Hubs013N.sound Hubs413F.sound Hubs445F.sound true 1 Joint.F1893.selected Joint.F1893.complete

end Seven.GateStar.Bank
