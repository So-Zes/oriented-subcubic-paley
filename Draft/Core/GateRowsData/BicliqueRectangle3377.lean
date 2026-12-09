module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs330FSound
public import Draft.Core.GateRowsData.Hubs345NSound
public import Draft.Core.GateRowsData.Hubs514FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3377

def table : Masks.Tables := Masks.Tables.stored Hubs345N.chart Hubs330F.chart Hubs514F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x684fb5d1c42e12, 0xd0a60d14f9d4ae17, 0x652fc71aa4882e, 0x65b1b6d2b50a5d,
   0x6851c549bcbc19, 0x6ab1b579bc8817, 0x65b1b6bab9022e, 0x6a8ca509ecac24,
   0xc71aeb0379402e11, 0xcb632ed57224ba22, 0xca5c4a7481204805, 0x685194c1c47c17]

def area0 : Nat := 0x60ebea251b2e0458ffe9c183

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6791c71308ca3c, 0x652fc712a8ea2e, 0x6ab0368ab8a024, 0x6ab1e6d2bd125b,
   0x68ee3561bc8817, 0x65af3551409624, 0x68519779ec6c17, 0x698ef652790244,
   0x6a942799947c17, 0xd49f8d7548f85c09, 0xd51c4b4509d4a024, 0xd0a6119719bc7817]

def area1 : Nat := 0x1989489df8811e80000826e88

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨3,4,5⟩ ⟨3,3,0⟩ false 2 &&& exteriorArea = Palette.area ⟨3,4,5⟩ ⟨3,3,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3377

namespace Seven.GateStar.Bank

theorem r345330514 : AllLabels ⟨3,4,5⟩ ⟨3,3,0⟩ ⟨5,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs345N.fits Hubs330F.fits Hubs514F.fits Hubs345N.sound Hubs330F.sound Hubs514F.sound false 2 Joint.F3377.selected Joint.F3377.complete

end Seven.GateStar.Bank
