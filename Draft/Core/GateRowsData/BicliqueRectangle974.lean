module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs110FSound
public import Draft.Core.GateRowsData.Hubs232FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F974

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs110F.chart Hubs232F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x34f923591c55, 0x333842ccb807, 0x34175b008e10, 0x2cf401a86e0e,
   0x308772c90e39, 0x32283a80f255, 0x674984008c3805, 0x339792f16079,
   0x33367ac8e440, 0x32e842c90e0e, 0x65316678540e03, 0x5e4c6471542804]

def area0 : Nat := 0x9c2f59bfc2770bf42d51bf62f109184d101c42cc13180770b3fb5deb7e25fef3eb5feb3da4e894f29beb1ab01291fb4f69

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x5d6c85aa388e05, 0x2fb742c9200e, 0x33e75ad51c0f, 0x3516fac8be07,
   0x2c7401288a07, 0x331922e51c14, 0x31e4c1cc941c, 0x2f364238aa0a,
   0x2f875b314e79, 0x64cdf591003800, 0x664eb4711c6403, 0x60ceb471908e06]

def area1 : Nat := 0x638490023808a1a480940030692063800002500000628080a188822b78ec6147821e0a2af9e2b78c40006828238028000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x68324238d4640a, 0x652e1401004e1c, 0x69ef8471a0aa0b, 0x34f923912a47,
   0x33384390ee5c, 0x34f922388e20, 0x33292bac8e1e, 0x2fb78a4d0040,
   0x5f69d200a81c06, 0x610b2260580e00, 0x688f25f9541404, 0x5f6cf49a008031]

def area2 : Nat := 0x105848416d26b49ed25843400000025af909e5ac0000504ca677b9aa691016c8c68a6da609a0000000480c6b8000138b

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨1,1,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨1,1,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F974

namespace Seven.GateStar.Bank

theorem r004110232 : AllLabels ⟨0,0,4⟩ ⟨1,1,0⟩ ⟨2,3,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs110F.fits Hubs232F.fits Hubs004N.sound Hubs110F.sound Hubs232F.sound true 1 Joint.F974.selected Joint.F974.complete

end Seven.GateStar.Bank
