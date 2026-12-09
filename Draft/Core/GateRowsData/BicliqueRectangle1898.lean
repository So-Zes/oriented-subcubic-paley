module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs325FSound
public import Draft.Core.GateRowsData.Hubs434FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1898

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs434F.chart Hubs325F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x34e9c365869c, 0x68c8a388c03016, 0x2ff6a0d46028, 0x3156cb0d3828,
   0x3368916c300a, 0x312551d47830, 0x34e7eb654676, 0x546611e0a04e18,
   0x5a862288c03404, 0x30e519a46028, 0x34ea24e1b29b, 0x35287220c43e]

def area0 : Nat := 0x17dc51f87eedff15dc10c15bc5d8c7bc5ff57fb59f97feddf17fc7bf8efea9b15dc79f35ac7fb8a3cfbf37ff7bfbffec9b

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x2c6351445a28, 0x33d9028c7828, 0x34e9b3fdb25a, 0x60efe6d94c501a,
   0x68ef16a2993635, 0x34e9b4397c31, 0x3154e2146014, 0x30e631fcd430,
   0x336893706016, 0x31283b711461]

def area1 : Nat := 0xc4360be91fc1df92fd4d7026b4ff96f74d7d0b549da7ed1bf441400092f0faf92f90470afa4fe9ef57ff52f5aad25ad907

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨4,3,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨4,3,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1898

namespace Seven.GateStar.Bank

theorem r013434325 : AllLabels ⟨0,1,3⟩ ⟨4,3,4⟩ ⟨3,2,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs434F.fits Hubs325F.fits Hubs013N.sound Hubs434F.sound Hubs325F.sound true 2 Joint.F1898.selected Joint.F1898.complete

end Seven.GateStar.Bank
