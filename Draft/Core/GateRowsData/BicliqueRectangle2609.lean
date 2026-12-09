module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs035NSound
public import Draft.Core.GateRowsData.Hubs114FSound
public import Draft.Core.GateRowsData.Hubs353FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2609

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs353F.chart Hubs114F.chart
abbrev Covered := Masks.Cover ⟨7,49,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x34d6e29cf26a, 0x61d0d4e1446428, 0x346632dc9c2d, 0x689337b350c230,
   0x3366e3011461, 0x3156da748029, 0x3236b28cc61a, 0x3368b33d0c2d,
   0x33667a60f226, 0x5b8a7519b8c24e, 0x2d460228a61b, 0x2dc67a64f25c]

def area0 : Nat := 0x440adb21a00024b84d9c013708c018286dbf8c6e1f7e06934000001f1acfbb7bd6ddc1fd7d3469cfe

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x33385b198028, 0x32b7921cc240, 0x2f86ea290055, 0x67afd7db186429,
   0x34f89355328a, 0x3387c300dc61, 0x3166e26d1461, 0x34e87b717c51,
   0x34b86b00d461, 0x3298abc8801b, 0x3334da38a218, 0x62abf260b45022]

def area1 : Nat := 0x2002506a4020508528352000000004028926b708cf2d5c90310441b0a0020548618153f00cecd97b28

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x2ff5fa28aa51, 0x34785bc9a861, 0x33a4da00be1a, 0x3387dac4d655,
   0x331893593079, 0x2fb4da00aa2f, 0x3338436d0228, 0x2c658a651451,
   0x3338431d1c0a, 0x2fb75ac4d42f, 0x3298abf5a847, 0x33a8ab19868a]

def area2 : Nat := 0x280080045681000000600c1a9a00c2b917a200003850000784003c2c45a373901a0622f000a0022b917a

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x3156a1e06830, 0x646d54d8c8501e, 0x62abf200a42c0a]

def area3 : Nat := 0x20004010000010000008000000001000008000000000000002000001000000000000001

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,5⟩ ⟨3,5,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,3,5⟩ ⟨3,5,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2609

namespace Seven.GateStar.Bank

theorem r035353114 : AllLabels ⟨0,3,5⟩ ⟨3,5,3⟩ ⟨1,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs035N.fits Hubs353F.fits Hubs114F.fits Hubs035N.sound Hubs353F.sound Hubs114F.sound false 2 Joint.F2609.selected Joint.F2609.complete

end Seven.GateStar.Bank
