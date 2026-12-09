module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs052FSound
public import Draft.Core.GateRowsData.Hubs103FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1167

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs103F.chart Hubs052F.chart
abbrev Covered := Masks.Cover ⟨28,14,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x333579e44c0f, 0x32d843c83c1b, 0x5e668168782407, 0x6a8e848a00d007,
   0x6a6d14c2050012, 0x62d0275ab4900e, 0x634fb7433c8e44, 0x5caae2b9181c0b,
   0x5e69d3e89c441c, 0x612c13c9cce055, 0x658a6238f07609, 0x5d09a471d8d048]

def area0 : Nat := 0x23969a2f78fbfb80000000000de3c0009eaa3969c200000001f619c21fe5ffb00007d85d20df308c49ea0000

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x604fb75ba11848, 0x5bed64c200aa04, 0x69b1e813c9640f, 0x648e23e89c3e0e,
   0x2d1602991c47, 0x6ab183e8ec380f, 0x694f2733816879, 0x66700431e4b813,
   0x520732a9201e07, 0x620fa449000e01, 0x6a92d84419d65d, 0x682c153218ae07]

def area1 : Nat := 0x6100000d610002ff852400000ca0000bb406100000d6130841080002f3a7096f3a5240000aca94903084000631c108

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6752d609e4580e, 0x688dd5917caa0d, 0x684f34b1e4b03b, 0x618a64f1544411,
   0x67524812e42e11, 0x329791e4aa07, 0x34b79b452c0e, 0x30f813ad0247,
   0x34c40194c016, 0x636f3541d83c07, 0x664e8699f43c1c, 0x5e2e5651e41c03]

def area2 : Nat := 0xca10010001b680000000928c00000000000000000f19f00928c08a000000844608000920800000000004e480009a488a4

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x5d0973e8e83c1c, 0x68a79340381803, 0x610fc591d8ac47, 0x694e660a98f213,
   0x69545863c87a1f, 0x61902609ccaa0d, 0x68b35609e4440c, 0x69513813c8220c,
   0x68b0c60a9caa3d]

def area3 : Nat := 0x860000000000016800000000000000000016800000860000004000288240001081040c00400000030010000000000367b

theorem checked3 : Covered area3 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,1⟩ ⟨1,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,1⟩ ⟨1,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1167

namespace Seven.GateStar.Bank

theorem r011103052 : AllLabels ⟨0,1,1⟩ ⟨1,0,3⟩ ⟨0,5,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs011N.fits Hubs103F.fits Hubs052F.fits Hubs011N.sound Hubs103F.sound Hubs052F.sound false 2 Joint.F1167.selected Joint.F1167.complete

end Seven.GateStar.Bank
