module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs033FSound
public import Draft.Core.GateRowsData.Hubs124FSound
public import Draft.Core.GateRowsData.Hubs444NSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3385

def table : Masks.Tables := Masks.Tables.stored Hubs444N.chart Hubs033F.chart Hubs124F.chart
abbrev Covered := Masks.Cover ⟨392,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x5d4b1502449445, 0xc35a8bf3b960441f, 0xd1a4cee6d288ce4c, 0x600f663ac4a813,
   0x656ce5b9f8b035, 0x6890477264dc54, 0xc1df0d95e2c5224c, 0x662f86cb2cf022,
   0x67af8659e0c645, 0x67af6750fc3413, 0x600ea6928d0637, 0x65f0453a34941f]

def area0 : Nat := 0x65106110002f7f000077c07fc8508db81b67ffc0d6067ff5fc9fd29f0002c7f0003b6b460c00004c2d07e96d31dceeffff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 392) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xcc5dcbb519e04a22, 0xd2e08ea58a449449, 0x67b3791254fc54, 0xc95fab13b9605611,
   0xd1a7d0478150320c, 0xcd9feea58279224a, 0x68122752547e29, 0x62af05b9b89445,
   0x62ae94a8fc5e1b, 0x646f4692c4d245, 0x662d25ba0cb24d, 0x60ef04a960a40c]

def area1 : Nat := 0x1080000000104000030d383fa09a03480b6826a0de92f8490900514400017b50000dfcd1fb96658f351b37e1535d11f5ff

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 392) hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xc51e0d25b9a49a45, 0x646f063265063f, 0x68d04672dd2237, 0x68107672c0a830,
   0x65f22581dc8a28, 0x5e0ce58214ce45, 0x6733175235064c, 0x662ea4aa34923f,
   0x67aff451849a11, 0x680f874ac0fc3f, 0xcf5a4a0419a4b04d]

def area2 : Nat := 0x530802009700028487ffc7b70a380b680132dfebfc53000800000000450000000028a00000000671043084020a8001

theorem checked2 : Covered area2 :=
  Masks.Cover.product (Masks.Product.column 392) hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨4,4,4⟩ ⟨0,3,3⟩ false 1 &&& exteriorArea = Palette.area ⟨4,4,4⟩ ⟨0,3,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F3385

namespace Seven.GateStar.Bank

theorem r444033124 : AllLabels ⟨4,4,4⟩ ⟨0,3,3⟩ ⟨1,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs444N.fits Hubs033F.fits Hubs124F.fits Hubs444N.sound Hubs033F.sound Hubs124F.sound false 1 Joint.F3385.selected Joint.F3385.complete

end Seven.GateStar.Bank
