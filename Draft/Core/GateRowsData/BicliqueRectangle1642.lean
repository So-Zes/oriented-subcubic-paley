module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs012NSound
public import Draft.Core.GateRowsData.Hubs321FSound
public import Draft.Core.GateRowsData.Hubs430FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1642

def table : Masks.Tables := Masks.Tables.stored Hubs012N.chart Hubs430F.chart Hubs321F.chart
abbrev Covered := Masks.Cover ⟨98,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x18d409ae7b, 0x17e398962c, 0x189b40e868, 0x19a441fc52,
   0x199a20ba52, 0x150a7cf227, 0x164a789025, 0x19634c5c25,
   0x16d3616460, 0x19aa107434, 0x188b090e6c, 0x19dbb5a62e]

def area0 : Nat := 0x884965129237f700027b6dfde212631beeff9ec000adcbff78849ed7f39fe7b00027b777db31f63199e6dffc000f7ffff7cc7d651631b7fd000396d77dbb7f6318b689edc000bffbff6edfd651ffbffff0002fffffdf96d0000960fdbc000ffbd8c6e5b565125817f58a6b5bd9efb96d5946ffbdfdf6dbffbfffec434000eb7bf6f0003ffdeb7b96d0003bfefffc000f7f7ffec4340006fbbfffdb6ffefeb7800000026bb5fd5651f39fffe

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x160aa0ca09, 0x170b253c42, 0x181b7d7a89, 0x189c29d668,
   0x19a440ac3d, 0x15112c4e09, 0x18437d126c, 0x2fc2a8b04407,
   0x19844612c2, 0x1699cc7627, 0x1a136cc029, 0x1a64014e2c]

def area1 : Nat := 0xce7fd2f2182dfdca6fdfdca6f39f56d6c63b7de29ad6f629aca6d00129e2df70000df48a6b10de4bc0008024000d6f4000ce7f10d00020098a6b10d8a6b10d16d2c63b1ae29af7f629ac43792f2182dff8a6bdffca6e009b6ccb68beecb683ffa5bd00019b3bdeeffb3ff0bfa76dd00146c4b78b8ecb683ff05b480249b22de23b92fe0bf8a0ac0002088b782fe1ffd3ff15b580241b02de2bf93ff0bfa16d3009608ee3bb8ed5b52ee95b5

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1a1c306c09, 0x171b253c17, 0x1731d89e16, 0x19ab298c27,
   0x17e220be1a, 0x1a23fd8416, 0x193b953c2c, 0x17bb95be89,
   0x1aa52a26ca, 0x14d0d85824, 0x1729b47a2c, 0x164a685a12]

def area2 : Nat := 0xb08d0053087c37082220ab0eee735054c2170d4000882ac2bb0ad4153085db508225be16d6a295014c21f09c208882edbfa0ad0052083c3708227be56d6a2b5014000d01c000a12a5bf39e541539c7c37082220af0fea5300002500000842210a2512948000000000000000000940842000065100000002108401210800009404010000842100684300000008004000210800029484010000401210a8438006a5310046519004842a10e401

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1a3c414427, 0x19cb64682e]

def area3 : Nat := 0x4110000000010c41110440000000000000000000000000000411000000000004111044000104400000000001044000000000000000000000000000000010440000000000104400000000000000000010c4530000000000000000000430000000010c00000000000000043000000000000000000043000000000000000000000010c043000004300000000000000010c000000000000000000000000000000000000000000043010c0000000

theorem checked3 : Covered area3 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,2⟩ ⟨4,3,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,2⟩ ⟨4,3,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1642

namespace Seven.GateStar.Bank

theorem r012430321 : AllLabels ⟨0,1,2⟩ ⟨4,3,0⟩ ⟨3,2,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs012N.fits Hubs430F.fits Hubs321F.fits Hubs012N.sound Hubs430F.sound Hubs321F.sound false 2 Joint.F1642.selected Joint.F1642.complete

end Seven.GateStar.Bank
