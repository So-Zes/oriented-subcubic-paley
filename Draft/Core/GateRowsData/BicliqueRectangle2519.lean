module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs503FSound
public import Draft.Core.GateRowsData.Hubs544FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2519

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs503F.chart Hubs544F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xc4620da6c2247e36, 0xc4da6ca5ba791665, 0x692da4ba0cba42, 0xcf66ade652789e36,
   0xd3661026d8d83e1d, 0xcadbabe37994ac47, 0xd0e10bc4a1bcca09, 0xcee54d046928440e,
   0x68efe4ba14841b, 0x64eff6ca95082f, 0x686f76829cb626, 0xcd6471336994bc36]

def area0 : Nat := 0x5cfe2eee2bfe2cd811e0408f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xbf1d4da2e8d05c25, 0xa8512682e9304819, 0xd09b4c948a245617, 0xc2e12a63297c1a09,
   0xc9d4284361744c1c, 0xc9e3ede66a104a0e, 0xcfe45175a2884809, 0xd0250fe6bb296412,
   0xcfe0cca530c83a09, 0xcee16d0218c84622]

def area1 : Nat := 0x2300940038101ab6eaf969700

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨5,0,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨5,0,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2519

namespace Seven.GateStar.Bank

theorem r034503544 : AllLabels ⟨0,3,4⟩ ⟨5,0,3⟩ ⟨5,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs503F.fits Hubs544F.fits Hubs034N.sound Hubs503F.sound Hubs544F.sound true 0 Joint.F2519.selected Joint.F2519.complete

end Seven.GateStar.Bank
