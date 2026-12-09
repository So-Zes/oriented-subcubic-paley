module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs415FSound
public import Draft.Core.GateRowsData.Hubs443FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2485

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs443F.chart Hubs415F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xcb1f4ce63b10f054, 0x6670858238b008, 0x64af24a9dc2207, 0x654f6781e88a08,
   0x650f967328f059, 0x5ecf44aa0cb010, 0x6590b74a087e28, 0x654f13f1681c08,
   0x6670563add0651, 0x5f4ce461e4b407, 0xbe9e0963b9146e31, 0x646cd4b1f0f222]

def area0 : Nat := 0x14000000003a1000000001894200400401412f00801a5bf967d3c4010003f7d0001255e4b900740c3240f97d10cecddf5f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x67b08672ccd437, 0x662f66e200b220, 0x67b255ba0c2210, 0x6670983bc1287a,
   0xcb1dc964199cc458, 0xcfe40e95907c2c13, 0x67cf63c950380c, 0x610f675a34920d,
   0x654f87a2c51c40, 0x666f675a990017, 0xd21e0cc5d9dc4a11, 0x65d2367ac88a13]

def area1 : Nat := 0x202e00039af806643b631800057c408463d90250000404801e02200001a9194000090dc65006904000002024

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x680f6672f09410, 0x6552274af10608, 0x651067a33d0658, 0x67f0874a34320d,
   0x67b04672ccce45, 0x69123751e08a0c, 0x6810674a511a45, 0xcf61af6659e0c811,
   0x658f278adc860c, 0x67f0867ae11a0d, 0x667205c200941f, 0x608cf4a9e8c208]

def area2 : Nat := 0x41300000a20cd5a000ec0146aa8a7b30494ba80198860c0080000c20000208030820010000c2082004008004000b1a3405

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x654f458a288010, 0x6812f822c9004a, 0x5f2f04a1e8ce45, 0x656cf672f0f010,
   0x656e95ba342e07, 0x68b3f823a56a13, 0x6512274a0cb020, 0x67ae74b2088a42,
   0x66504782dd6445, 0xbc16e9135914600c, 0xcade4b7421882207, 0xc39eccb4c9e44c1c]

def area3 : Nat := 0x400047080201000200090630a04a27483d2936980203290422000c0300000000002c038414802a1980009004c21a21cc01

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0xc8de0b73c1b89a45, 0xc962ae73c064220c]

def area4 : Nat := 0x208040000800000000000000080

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2485

namespace Seven.GateStar.Bank

theorem r034443415 : AllLabels ⟨0,3,4⟩ ⟨4,4,3⟩ ⟨4,1,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs443F.fits Hubs415F.fits Hubs034N.sound Hubs443F.sound Hubs415F.sound true 0 Joint.F2485.selected Joint.F2485.complete

end Seven.GateStar.Bank
