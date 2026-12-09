module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs140FSound
public import Draft.Core.GateRowsData.Hubs352FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F358

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs140F.chart Hubs352F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x355a43f590a4, 0x3549d370d623, 0x31b8b28d244e, 0x352a4458c408,
   0x352a3464ec18, 0x3488dc054632, 0x3297333ce228, 0x62aa4238902a05,
   0x354a73895c71, 0x3558cc35c43c, 0x352a346cea06, 0x31c7eb955430]

def area0 : Nat := 0x16fe7ef066a08f17f400fdcbc3cd002c5ff14bc30f16be4df14e666b97fe00c15d429f1ca020807f05750ef828f16ca45b

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x2e0389847805, 0x68d1b5aa8d243d, 0x68af25721cd402, 0x34e82b207c32,
   0x3559d3f5ac49, 0x31a61ab14867, 0x35471b115475, 0x2e64f194b828,
   0x3466926c762c, 0x3145628cce30, 0x5a8c856220602d, 0x67319299143418]

def area1 : Nat := 0x4278090514518d000088202114515670000022c0b0000119f10ccd2e219c9aa0628574042470b018c18a10d056c04acdfe

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6ab487eb212c26, 0x34680ab94864, 0x3443b0a83001, 0x31b61aa8e23c,
   0x3157eab94805, 0x3136e9cc6c30, 0x31986b5d3c61, 0x33561aa91450,
   0x3528ec54c408, 0x354a73898e3e, 0x2e663af93c8a, 0x616a31d8a00c02]

def area2 : Nat := 0x59e401280ed02501c872f54bc0120001177008042b90ed025434a0cc10e5435237800021088ce10000944d2400000c5df7

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x68cc0518f4480c, 0x6a8e33b1885c02]

def area3 : Nat := 0x800000000402000000000000000000000000000004a00000000000000000000000000200000000008000000000000000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F358

namespace Seven.GateStar.Bank

theorem r001140352 : AllLabels ⟨0,0,1⟩ ⟨1,4,0⟩ ⟨3,5,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs140F.fits Hubs352F.fits Hubs001N.sound Hubs140F.sound Hubs352F.sound true 1 Joint.F358.selected Joint.F358.complete

end Seven.GateStar.Bank
