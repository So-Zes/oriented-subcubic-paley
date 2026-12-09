module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs341FSound
public import Draft.Core.GateRowsData.Hubs553FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2361

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs341F.chart Hubs553F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3377a1b09c25, 0x3376f27d1620, 0x686f462a7c4a10, 0x66efe2c8cc4019,
   0x69cf46d1483010, 0x69325522110466, 0x3437a330ac20, 0x2f5662086410,
   0x32792a94b222, 0x612ef331243212, 0x2d64f9e8a42b, 0x33077b206a25]

def area0 : Nat := 0x220860104833f9c2275a5ff9a0090483ff9f6af341ffafffb328800800033bf0003f2bff980000283fddf68e348ffaffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3096627cb249, 0x33e7ab40f820, 0x2cc5b27d0810, 0x5d6a432164401d,
   0x33a6f2d12410, 0x31f6620cf459, 0x309319586419, 0x32e84ad50459,
   0x327852ed0410, 0x3015da946425, 0x3278bb00b215, 0x3176427d1610]

def area1 : Nat := 0x3be40000800f860000a4af07c8087a17f9f39646402860ee97f180000000ec25a40dd49260948bb02b9e7f7a9c43c50ed4

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x3376f27c6420, 0x32e80a94f659, 0x62eec321243010, 0x66f333d0d84012,
   0x690f44f904220c]

def area2 : Nat := 0x761cc0300000000000390100400010102002410e502f18406261000000000000000000000400000000006404000af15001

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨3,4,1⟩ true 1 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨3,4,1⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2361

namespace Seven.GateStar.Bank

theorem r034341553 : AllLabels ⟨0,3,4⟩ ⟨3,4,1⟩ ⟨5,5,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs341F.fits Hubs553F.fits Hubs034N.sound Hubs341F.sound Hubs553F.sound true 1 Joint.F2361.selected Joint.F2361.complete

end Seven.GateStar.Bank
