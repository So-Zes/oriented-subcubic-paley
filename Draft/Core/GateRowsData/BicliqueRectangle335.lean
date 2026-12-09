module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs115FSound
public import Draft.Core.GateRowsData.Hubs140FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F335

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs140F.chart Hubs115F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6ad1c72aac0a02, 0x637085520cec04, 0x6ab19732ace43e, 0x6a6e2679c4943d,
   0x6ad523b1c47a02, 0x63b1c72b88e604, 0x6a91d719d80401, 0xd5a8ee23a0f4742c,
   0x6a51d559d80c01, 0x6a9518eb8d5872, 0x6aae2548ec0803, 0x6a1196b1d8a004]

def area0 : Nat := 0x16f85a6943c514b4fd7ff0dee52f433a93f56fc21b1cfc08e17d81a6967c597b6fd6ff0dee52f435e93f52fc21b1dfc1cf

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6a8e6572a0e439, 0x6a51d389bc7606, 0x65918709d47431, 0x6a5198b354a604,
   0x634e656a90c001, 0x636e6551c47a20, 0x6a91871ab8ec73, 0x3518d2b0ea06,
   0x6a5358cb90e63e, 0x6a8e3571d8e801, 0x630e6722a4742e, 0x6a8e5451d8aa02]

def area1 : Nat := 0x40c440156b51ef22d824012900b056f442420000a442d456b077c519108412822dc14110800b0108042526341000000450

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6ad54712b0e203, 0x6a51e722b4e608, 0x6ab338c9147602, 0x6a11b551d47a3b,
   0x6ab1b732a08232, 0x6a71c732b47210, 0x6a71e549c87a20]

def area2 : Nat := 0x21c887e00000042208d32000000000000822148d360000878215881600000020000c22020000045b00802148ca60200000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F335

namespace Seven.GateStar.Bank

theorem r001140115 : AllLabels ⟨0,0,1⟩ ⟨1,4,0⟩ ⟨1,1,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs140F.fits Hubs115F.fits Hubs001N.sound Hubs140F.sound Hubs115F.sound true 1 Joint.F335.selected Joint.F335.complete

end Seven.GateStar.Bank
