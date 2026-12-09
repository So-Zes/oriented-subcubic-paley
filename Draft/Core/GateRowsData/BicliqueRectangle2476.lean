module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs151FSound
public import Draft.Core.GateRowsData.Hubs443FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2476

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs443F.chart Hubs151F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6750167a008e40, 0x69101641e43807, 0xd3e6cfa7926d3486, 0xd3a911467a383016,
   0x6592588bc8f224, 0x69efa7932cf40e, 0x69b146ea1cce40, 0x674eb52200b847,
   0x6911667a390e47, 0xcb22b116026cf25f, 0xcea02dc6b2dd1c6f, 0x66708642c91424]

def area0 : Nat := 0x18800023ce0002efbadfc1ba9bbe3b67f7aff2ff7839f00000004007b6b0003c4379ed001c90da7971acc037cefb69

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x69123521905007, 0x6590175218641c, 0xc05f0eb6e1006008, 0xcce51084a2383017,
   0x68f4680b58f21c, 0xcda691587b6d2c55, 0xcb24b15602dcf26a, 0xc219e864011c5a12,
   0x667086e2c86417, 0xcade0d661add001f, 0xccdf2b24a11c5024, 0xcf9ac8a359381007]

def area1 : Nat := 0x2090400808c837c03512f0002430a09f418c0b7027a09fc26000009018654f680046f985366ad1bee5259a6e51d908c5b5

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xbe9ced6619e42a0e, 0x30f79258d655, 0x34f7d3c8f24e, 0x68d01439006013,
   0x69101642dc300e, 0x690eb67a750040, 0x62ccf522390040, 0x6731467a1c6424,
   0x667086d970a21f, 0xcce290b7835d0e5c, 0xd0e22d65f9e4aa3f]

def area2 : Nat := 0x425049202914ec420800052544be93bb4be12594b442d90c521000000000208810a1472fba34e8d5eb2e25b4b872b3ea03

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2476

namespace Seven.GateStar.Bank

theorem r034443151 : AllLabels ⟨0,3,4⟩ ⟨4,4,3⟩ ⟨1,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs443F.fits Hubs151F.fits Hubs034N.sound Hubs443F.sound Hubs151F.sound true 0 Joint.F2476.selected Joint.F2476.complete

end Seven.GateStar.Bank
