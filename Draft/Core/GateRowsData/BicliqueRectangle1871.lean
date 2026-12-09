module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs112FSound
public import Draft.Core.GateRowsData.Hubs404FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1871

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs404F.chart Hubs112F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3538e3955470, 0x3538cb8d5a71, 0x6a8e873aa4ec3b, 0x3508db8ce004,
   0x6ab1e541c4580b, 0x6a519729d89046, 0x3548cb94e03a, 0x6ab1e8db955071,
   0x31a702a8ec3b, 0x6a11c711c47a28, 0x6a918409a07405, 0x6a718570f03c16]

def area0 : Nat := 0x54b37314102f7cab7b460f5d6252fde485cbebb121000000050924224102f7c6ffb460f194270f9e595c6eba002

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6a119571107e04, 0x6aae1441f47802, 0x69d0d709e07002, 0x3528f2a4e802,
   0x6a51c70ab52031, 0x632e0560f4280f, 0x6631e712a4e60d, 0x694e55f2b0e03b,
   0x6a4e6449207a16, 0xc6220f378ba08601, 0x319702a8e83b, 0x5ceae3f1c47602]

def area1 : Nat := 0xa06900100008ce00094a550d0002431845292eb08c4350ed710ac0000000084000108188480400002212c00d00090a8491

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x65d1a541cc4e21, 0x6a10c731c47a0a, 0x6a0ac398f8421f, 0xcf630e648050160a,
   0x35472ab0ec38, 0x31b729c07801, 0x632d164aa0e803, 0x6a90d729d8700b,
   0x638e555241183b, 0x67f1a389347614, 0x5c6ad35168ae04, 0x68ce873aa4e63d]

def area2 : Nat := 0x8a3c0000000250000024004d800001c23320a3035c808c20800002514015b7f00000121df80100040f32042471c499ea1f

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x66b13560ec420d, 0x6a105732b02c0a, 0x6a318598f45814, 0x630e2609cc7a14,
   0x6a2fe71ab07027, 0x6a0db561cc420d, 0x6511e78ab4e80f, 0x642e55b9d8da3b,
   0xcd1c2933a1bcb43b]

def area3 : Nat := 0x2b000400001842500068000000000004300410050000001800003d4000000005002100010461565

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨4,0,4⟩ true 0 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨4,0,4⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1871

namespace Seven.GateStar.Bank

theorem r013404112 : AllLabels ⟨0,1,3⟩ ⟨4,0,4⟩ ⟨1,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs404F.fits Hubs112F.fits Hubs013N.sound Hubs404F.sound Hubs112F.sound true 0 Joint.F1871.selected Joint.F1871.complete

end Seven.GateStar.Bank
