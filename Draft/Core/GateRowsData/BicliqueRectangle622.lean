module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs040FSound
public import Draft.Core.GateRowsData.Hubs204FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F622

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs040F.chart Hubs204F.chart
abbrev Covered := Masks.Cover ⟨7,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1089c15c27, 0x110b82aa16, 0x11ca9a2216, 0x1189355c27,
   0x12f1a6aa16, 0x1202989e16, 0x1730690c4f, 0x100b6ea834,
   0x10117e3268, 0x13a8d9342c, 0x11b0fa6827, 0x1291d62216]

def area0 : Nat := 0x13f022021fa0200cc24a40bb0

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x102d493427, 0x101c726816, 0x11a1a6362c, 0x131a88a02c,
   0x17f54cde27, 0x152c79ae16, 0x1001b6aa16, 0x1a20da2216,
   0x11c1a2a416, 0x10234ea834, 0x10bb4ea834, 0x119d15342c]

def area1 : Nat := 0x1548a8c12542d4a1203188148

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x140259a427, 0x16b9795227, 0x11ecb09a16, 0x11f16d4c16,
   0x11f0a54c34, 0x153409a634, 0x1571bda634, 0x203074728868,
   0x13686a8a68, 0x11f18d949a, 0x10ed55949a, 0x20203d494434]

def area2 : Nat := 0x11084c210003a3f9cff676

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1380d15227, 0x18d1bda634, 0x1001b66816, 0x11ac09ae2c,
   0x14b4e09e16, 0x153474da16, 0x11d514de16, 0x136b5e2216,
   0x1454e09e16, 0x1201a2a416, 0x13993d5227, 0x18f271a427]

def area3 : Nat := 0x9b685f8000d2b00000002001

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x1a9c48d22c, 0x156ce09a16, 0x1322180c4f]

def area4 : Nat := 0x2098471c00004140000000105

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) = mask 98 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

end Seven.GateStar.Joint.F622

namespace Seven.GateStar.Bank

theorem r002040204 : AllLabels ⟨0,0,2⟩ ⟨0,4,0⟩ ⟨2,0,4⟩ :=
  Masks.labels Hubs002N.fits Hubs040F.fits Hubs204F.fits Hubs002N.sound Hubs040F.sound Hubs204F.sound Joint.F622.complete.read

end Seven.GateStar.Bank
