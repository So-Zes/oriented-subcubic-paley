module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs112FSound
public import Draft.Core.GateRowsData.Hubs311FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1814

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs311F.chart Hubs112F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6a918569d83e18, 0x3538cab4ec3b, 0x31e729d07401, 0x6a318730f44e0b,
   0x6a6e5561d89e1b, 0x6a518569d84e16, 0x3548f381503b, 0x6a31e729b4762f,
   0x6a11e531d06e02, 0x66f1e72a50e848, 0x6a9183b14c3c16, 0x6a11e549f47628]

def area0 : Nat := 0x622dc03382e5be1a6a18b922e809000079e4e2dc86322cd2fb22fd0b3a1e5bf1a5218b1220000100479c8027d8f322ed2f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3508d398ec3c, 0x6511770ab5203b, 0x6a143851cc7821, 0x6a6e54a9f41e04,
   0x6a71972aa0600d, 0x634d3569d87626, 0x69d1a82b815876, 0x6a70772adcc217,
   0x630e16a264e80a, 0x630de581cc9e17, 0x65ee6541b4bc2e, 0x6a4e6541c4780f]

def area1 : Nat := 0xc810184ae00401c8961058206f20440400088021056c02014ec996d7ae3bc234e3c586260975bbeb92018a281042e0bc37

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6a6df3e1d87404, 0x694fe732b54a14, 0x66f0265af8f825, 0x630e5548f80802,
   0x63ce5540e00a04, 0x35272aa0e804, 0x6a70263aa07401, 0x6a10769a2c7a24,
   0x6a2e7529d8761e, 0x6a11a852b07c13, 0x5c2ae2c0ec0c04, 0x6a6e768a68e833]

def area2 : Nat := 0x5749d382b2a69b0402599c778882bf6c491520309f6309190e4b1022020008002019aad884080000028af4b00000001c22

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x686fe528b4521a]

def area3 : Nat := 0x80

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨3,1,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨3,1,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1814

namespace Seven.GateStar.Bank

theorem r013311112 : AllLabels ⟨0,1,3⟩ ⟨3,1,1⟩ ⟨1,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs311F.fits Hubs112F.fits Hubs013N.sound Hubs311F.sound Hubs112F.sound true 2 Joint.F1814.selected Joint.F1814.complete

end Seven.GateStar.Bank
