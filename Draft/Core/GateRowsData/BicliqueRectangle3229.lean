module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs142FSound
public import Draft.Core.GateRowsData.Hubs233NSound
public import Draft.Core.GateRowsData.Hubs334FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3229

def table : Masks.Tables := Masks.Tables.stored Hubs233N.chart Hubs334F.chart Hubs142F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x8025a98a7b80d816, 0x404d886290a427, 0x4085260d20d816, 0x5830c6bab29e34,
   0x8e4e50277ab69234, 0x8c65caca59da1434, 0x8e690708d5515c34, 0x82a051daa398d816,
   0x8123c9ba9a8ca427, 0x8380ead443f5b02c, 0x81c391e30518d816, 0x55851a53957a68]

def area0 : Nat := 0xb200000b40a3949f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x8e572c960cda1434, 0x98802aaa3380d816, 0x8a80c5c8514d4827, 0x88c0a875e9ba9016,
   0x8e04b0c641ba9016, 0x8e0574a3214d4827, 0x95032c119356022c, 0xa4e4e2c441d69016,
   0x4a234a73f1b02c, 0x4011a6fa90a427, 0x4726886a84a427, 0x400ac30520d816]

def area1 : Nat := 0x2002401061c1081126a042001

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x9c94c886438e022c, 0xa6d3edf7b9d69016, 0x54942443f5b02c, 0x91ca0df190f94827,
   0x690fc6fa8ca427, 0x871ba384bb8e022c, 0x8e4de60321d69016, 0x81cb870938f94827,
   0x602a130518d816, 0x46d4630380d816, 0x468a36f9c0a427, 0x4cafd440e1b02c]

def area2 : Nat := 0x10040c4380ca00a6225580000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x860003e4bb8e022c, 0x47a62aa520d816, 0x4011a173621434, 0x88c0075938f94827,
   0x4aaa36f9c0a427, 0x420044fb6a9234, 0x400c853b8e022c, 0x8e072308ca1dba60,
   0x5fac26214d4827, 0x80450d8aa14cd816, 0x810606c55354a427, 0x80830528c9b9b02c]

def area3 : Nat := 0x5c592482584a6904a0000000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x470c544405b02c, 0x4643ba73f1b02c, 0x804de8da5b621434, 0x8007a01a2b751660,
   0x4c87686a84a427, 0x82008be9b215be34, 0x801c6c23214d4827, 0x800eb1019356022c,
   0x404d75ea25be34, 0x8e000ac71c391660, 0x61866380ee9016, 0x81c4adf9b1da1434]

def area4 : Nat := 0x93801201044d748020000000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x694331c3954827, 0x8008d49523151660, 0x91ddae0808b94e34, 0x9b8c8c99b29e1434,
   0x946848b87d514e34, 0x8c9f8de604668e68, 0x458c84427e9016, 0x401363045d4827,
   0x462468132294a6, 0x8ed88ac8cd1d7a68]

def area5 : Nat := 0x200209404100000410004b64

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : ((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5))) = mask 98 := by decide +kernel
  exact covers ▸ ((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5)))

end Seven.GateStar.Joint.F3229

namespace Seven.GateStar.Bank

theorem r233334142 : AllLabels ⟨2,3,3⟩ ⟨3,3,4⟩ ⟨1,4,2⟩ :=
  Masks.labels Hubs233N.fits Hubs334F.fits Hubs142F.fits Hubs233N.sound Hubs334F.sound Hubs142F.sound Joint.F3229.complete.read

end Seven.GateStar.Bank
