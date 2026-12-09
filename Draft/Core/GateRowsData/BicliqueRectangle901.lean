module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs011FSound
public import Draft.Core.GateRowsData.Hubs412FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F901

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs011F.chart Hubs412F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6ab518caa8ec3c, 0x6a9538f38d5405, 0xd5a3b19711cc7803, 0x6a550731c07805,
   0x67ef6712a8ea3b, 0x630a93a8f80601, 0x65f1b71ab8e821, 0xd5234e15aab95470,
   0x6a51c49a347a06, 0x60ace5a9c47805, 0xd4a32e5398500c05, 0xd5a30e471aa8ea38]

def area0 : Nat := 0x7627f8b7426f8b9c2fd0bde66d8392071095646c035a44a8afe7f79ff67ffafbe3fd9fde3cd95ee2f18df60ed0b54a4faa

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xd4a50e7419245a1a, 0xcfe44d5631044205, 0xd528106792e09808, 0x6aaf671b88e83e,
   0x6a8ee571d49202, 0x6ab22712b07c08, 0x64d1e3f9107402, 0x6a31e742a88621,
   0xc71ccaa1d8840a03, 0xd4e0eb53a8f87405, 0x636e14a9d47c3c, 0x6a91a672b8ea70]

def area1 : Nat := 0x8c0b281ef2bd813809f83262a083f70f4013a0ad83a42a5019000000e028c82fc20200b26a008920ad828020090b208000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x654e3571d4e23a, 0x6511c672a0ea05, 0x67f1b79ae07614, 0x6652073254863e,
   0x6811c742a8e214, 0x640bc4718c7821, 0xd5152761e8280c03, 0xd563b0674ab5520d,
   0xcca0ef05e2c02808]

def area2 : Nat := 0xc620b08a00028aae2a5010e12a88c23538f90241082822288000300102012110a080000402082000318300000000001001

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨0,1,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨0,1,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F901

namespace Seven.GateStar.Bank

theorem r004011412 : AllLabels ⟨0,0,4⟩ ⟨0,1,1⟩ ⟨4,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs011F.fits Hubs412F.fits Hubs004N.sound Hubs011F.sound Hubs412F.sound true 2 Joint.F901.selected Joint.F901.complete

end Seven.GateStar.Bank
