module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs012NSound
public import Draft.Core.GateRowsData.Hubs123FSound
public import Draft.Core.GateRowsData.Hubs304FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1613

def table : Masks.Tables := Masks.Tables.stored Hubs012N.chart Hubs304F.chart Hubs123F.chart
abbrev Covered := Masks.Cover ⟨98,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a24ee1254, 0x17ebbdda21, 0x151958960a, 0x176b1cf645,
   0x191ad0f812, 0x1983c56e1d, 0x17bb35224b, 0x177bb52812,
   0x16825c8c13, 0x196c257877, 0x17cbc0ac12, 0x193a30841f]

def area0 : Nat := 0x94bf3ffc0366bbfafe7eb0feb5bdd6f710d36dfc2f1ff8c2396dc7be16d0fbfbaee5b736de5bf0a6a5bd3aee6bb908e7bf16d33ffd6f429acffc3ea1ffa5bfcfbf5bd16d342f9fae5bd96ff7ffd6f4fbffafe7ffbffe10d8a6bfdf643f7db643e39f16d190f7d7df7f36ddfff36dc0008a6bb9f74beebb643eebb96f629adf7df7bdffdfffbefe7beff7ffdf5d667be5ff45b496f4000e43ddbf16d1fff84365bd8a6bb9f74befbf76fed2f

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x194158961d, 0x19cb41328c, 0x19ec24b409, 0x19dc803a12,
   0x1a040ddcb4, 0x17bb9d080d, 0x17525d1e43, 0x198425e25a,
   0x197c1d6856, 0x1a7bccf60a, 0x14aa409409, 0x177a0c9637]

def area1 : Nat := 0xb7fa29a23189cf042639baf7c8c60001cd77bfcbed5144bef231a29a7bfdeff2bb36dbabfa5bcd7f5451d7f4bedd7f41018a6a7be5565ffd2fb77ff8a6adfe9ef88c6b7fc1098a6a7beb7fa7be735ffff2fb76dbaffefe7908fee7f39ee63ff9d9c7979e423fb9d8c6908ffe7671efe763198c6fb9eee3fb9c1c7b98e4230002423b98ee6304041c502080000002ee302081c7000008263198c604059c7671c1c5908d8c6f39e4a36318183

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x18fad08c13, 0x1984895e54, 0x197c25deb0, 0x19dc25ce0d,
   0x176b40f614, 0x1994191e56, 0x17db410645, 0x16723cce56,
   0x1951588c12, 0x177b9d2a09, 0x1a64d1e294, 0x19fa890e20]

def area2 : Nat := 0xd04f413a7ea653800a6531944000900c000d04c0000000000f7ee403f7eefefafba4032fb2dfbd04fdfb59466531944ff95047413d04dffdafb80003ff49f8900cbfc2fb0becb7ecbfcb7ef413f7ef413994e6533ff4d78f4f79ef326f92d0000dfb25a3d3dfdf5651fdf7f7d25a09681043fff59440007de49ebb0cc000b2ac88bf4bfd2f0000d781040968326c00000009ebf5bf92de5b488bf4bec2327aec3310416517b6ec23f9cc000

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x19841d607b, 0x1982d9181f, 0x17ebbc8c21, 0x177b412e7c,
   0x1a7c80960d, 0x19848dbab5, 0x183ad96069, 0x198ba4f860]

def area3 : Nat := 0xb08c000b08c00000000000000000b08ec230000000b08c0000002c23b08c0000000000000000000004b400004b412d0000000000012d00000000000000000000000000000000b2dc0000002c23b2dc00012d0000c43710d3007f3fccb400012407b100000001ac43200c82cb30ec40003006f230c80eb1b08c3b10000000becc7b00ec4490ccb710d12437bd0c807b100007b13004c010c803201ac4490def710d1243d2f1240c01

theorem checked3 : Covered area3 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,2⟩ ⟨3,0,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,2⟩ ⟨3,0,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1613

namespace Seven.GateStar.Bank

theorem r012304123 : AllLabels ⟨0,1,2⟩ ⟨3,0,4⟩ ⟨1,2,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs012N.fits Hubs304F.fits Hubs123F.fits Hubs012N.sound Hubs304F.sound Hubs123F.sound true 2 Joint.F1613.selected Joint.F1613.complete

end Seven.GateStar.Bank
