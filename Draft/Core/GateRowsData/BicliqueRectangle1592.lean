module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs012NSound
public import Draft.Core.GateRowsData.Hubs300FSound
public import Draft.Core.GateRowsData.Hubs451FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1592

def table : Masks.Tables := Masks.Tables.stored Hubs012N.chart Hubs300F.chart Hubs451F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x686f44fa2c962c, 0x66917609b46619, 0x68b327f2991619, 0x66ef76fa7c9225,
   0x695176c1b4c019, 0x6610a6c2bc962c, 0x604df52a2c9e2b, 0x6870c76361342c,
   0x64f177627d102b, 0x66f174ba48c019, 0x692d0499a0a419, 0x6950c6c27c9e2c]

def area0 : Nat := 0x5ab36adaaf3e2c59a762c58b

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6951169a7ccc16, 0x6951769b04d816, 0x622c952a20bc19]

def area1 : Nat := 0x46510a37428a010010000000

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,2⟩ ⟨3,0,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,2⟩ ⟨3,0,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1592

namespace Seven.GateStar.Bank

theorem r012300451 : AllLabels ⟨0,1,2⟩ ⟨3,0,0⟩ ⟨4,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs012N.fits Hubs300F.fits Hubs451F.fits Hubs012N.sound Hubs300F.sound Hubs451F.sound false 2 Joint.F1592.selected Joint.F1592.complete

end Seven.GateStar.Bank
