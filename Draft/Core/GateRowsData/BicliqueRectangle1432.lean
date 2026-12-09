module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueWidths
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs321FSound
public import Draft.Core.GateRowsData.Hubs503FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1432

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs503F.chart Hubs321F.chart
abbrev Covered := Masks.Cover ⟨28,49,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x2a13c89c1c0c, 0x19ac09d660, 0x1a2a993c17, 0x18e409ae50,
   0x188be8ba1b, 0x1509b49e24, 0x150220f22e, 0x17137d4289,
   0x1899d4d024, 0x1a1368c03c, 0x17e3245827, 0x1a2b7d929e]

def area0 : Nat := 0xebdca3db9d7fff01a3fde7dfc06700017aeffffff7ddfffff0000000000005f01bfffc7dffff7bfbff7f01fc000dd79700d11800001fdbdf01bffa47c028e8d1fffbeff1b4007bfc07fffdefeffffffdbffffffffffc075e600f27016ed947b72dff8da003dfe03fdfffddedfffff446000007f6fff6fa7b7007ffbfca34fffdf80d001a7f007fffffc0007f6e000000000000ffbfd3dfffffc6d001eff01ffff728f68ffff7fff77b7ffff

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1509802c0d, 0x17e220e25d, 0x1a63f05e2c, 0x18997c2c07,
   0x1759e4d050, 0x1a7d1204a1, 0x15fa984c16, 0x1a137dac2c,
   0x18c4094289, 0x196268a016, 0x18a37d3c60, 0x14f168581c]

def area1 : Nat := 0xbdfeff3bf45000000000000000000000000017baff77fdb000000000000007ffbfbb7f5e02c7fe457f80be6807fd000057edd7b76fe0005eebff47f255ff7fffdafd1417fefe01fd7800089efb0cd007f600003f25a34fab603fd1d000000000000052000005e0347e61ffb7da68002201cc310017feffd1fdfd7348bffb0c42b9a01ff400015cf80ffa002faf7987fd0e4957008acf3bf4505f9b3805e5e036faffeffffd0a400000bc068

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1a5409ae2e, 0x1a5284da5d, 0x1a5408c017, 0x169a249e07,
   0x186411846d, 0x19a4acde27, 0x16bafc8e34, 0x189c2dd668,
   0x1471a09a16]

def area2 : Nat := 0xbf32200bc05a374bf00dfb80000000000000000000000000000000000005a374bf00dfbbf3fedbbe2ff80000000000000000000000000a374a700000280001f806fdc00000000000000bf32200bc0500003f00dfb80003af6e00000001dff75780d79407fbabc000000000000027fff40004fa7bfffafe027d30000000000006fcbabf809f0b5ff75fc000260000000000009ffffbdb93e9800003fdd5e000000000000000001dff75780

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,1⟩ ⟨5,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,1⟩ ⟨5,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1432

namespace Seven.GateStar.Bank

theorem r011503321 : AllLabels ⟨0,1,1⟩ ⟨5,0,3⟩ ⟨3,2,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs011N.fits Hubs503F.fits Hubs321F.fits Hubs011N.sound Hubs503F.sound Hubs321F.sound false 2 Joint.F1432.selected Joint.F1432.complete

end Seven.GateStar.Bank
