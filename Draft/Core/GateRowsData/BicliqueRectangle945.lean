module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs051FSound
public import Draft.Core.GateRowsData.Hubs210FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F945

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs051F.chart Hubs210F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd58e439, 0xb915639, 0xc75c872, 0xd5a3aab,
   0x18e98c7203, 0x1ab3906a05, 0x1632ace406, 0x1439446a00,
   0x1ab18c720b, 0x18eae0e432, 0x18e8e43415, 0xaace400]

def area0 : Nat := 0xfff7fffffdfff5fffdffdefdffbffefffbffffeffffefdfbfffffffdffffffffffdffdfffffffff3fbfffffffffff7efdffe9fff7ef9ffb7ffdffffffdffdfff7ffffff6ffdbff7ffdffffffffffaffffffe7fedffffffffffffffffd7ffffff7ffffeffffffffffffffffffffeffffffff7ffffffffff7ef7ffffffffefefbffeffffffdfbffffafffffbefffdffffffffffffffffd7ffffff3ff6ffffffffffffffffefffffffdfff7fff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1722ac6a32, 0x17230cd617, 0xd59c8ab, 0x16a1706200,
   0xc74a200, 0xd18e439, 0x1ab2706207, 0xd5a3a39,
   0x17fb0ce402, 0x1a7c555604, 0x14e1c8521c, 0x1869c89c24]

def area1 : Nat := 0xf7dffefffbfce7bfadbee6fbadb36febfeff88fe7bfdecffffe7ff9ffe77e97ba67f9d3e73fffcd7fb6f3733f1fdd7cbfcffbfbfffebffbfffbffefefbedb7f3dfff7f6def73becfff7deefefbffffdffffeff7fffef2decb783587bfabda0d62afaffefabaf6f9ff2beeff7bfffbfbdfe7ff9d7ed6fbbfef4f9cfefbfdffffdfdeffffffefffbfbfce7ffffffdffb7ffffbbff7dfacfffffdf7bbeff63ff9f6bbfaefd2ffefee3bdefffa9

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1ab335564e, 0x1a7390c604, 0x16a2ac7e39, 0x1ab4749043,
   0x18eaacfe4e, 0xb914639, 0x155a286e00, 0x1559688600,
   0x1a73900601, 0x186b187201, 0x13e1445a03, 0x1721c87a0a]

def area2 : Nat := 0xf7dffd7ff97df5fbd77757ff6dfbffeb5b9ffecf787cc6f7926888822208a003860882ac28fecff37fed3b32f697fb7bed8ed3ff5efd7df5fbd57f5ef97fdfff7f9cf3752fdf9f7bbcffffffffffafdf7ffe7ffdfffff72ca53be675dbe3275cbff686c6110d6d1cf49cc56f536c2c966a5adb6becafbe77dafba0000000000000000000000003745cf5910442107435f563d6befb39efeb9806fa7ffaefef81b0224bf7a57c2638d5e3ffa

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x17217c7214, 0x18ea50e415, 0x17217c721a, 0x1a73587220,
   0x1431c87221, 0x16e1c86a29]

def area3 : Nat := 0x9747fcde115bccf314410090252946b10846eb0e28c434b280000000000000000000000000ffcedb794c3b736591b60b480000000000000000000000000000000000000000000000000d675cd4e537df5fbf5494fdb63daaca3ffb79c6afa5d62af2842508442119cc210318d25234d38821920bbcde791c60f79000000000000000000000000358d2d2394dd6348404905b4cb7cfb28e72798ae8a3108afe908463118c4f3148404100641

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

theorem complete : Covered (mask 1372) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| area3)) = mask 1372 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join checked3))

end Seven.GateStar.Joint.F945

namespace Seven.GateStar.Bank

theorem r004051210 : AllLabels ⟨0,0,4⟩ ⟨0,5,1⟩ ⟨2,1,0⟩ :=
  Masks.labels Hubs004N.fits Hubs051F.fits Hubs210F.fits Hubs004N.sound Hubs051F.sound Hubs210F.sound Joint.F945.complete.read

end Seven.GateStar.Bank
