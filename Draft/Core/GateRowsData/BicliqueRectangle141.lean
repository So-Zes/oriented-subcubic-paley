module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs044FSound
public import Draft.Core.GateRowsData.Hubs241FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F141

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs044F.chart Hubs241F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x66d1553a28c208, 0x6970e5f168601a, 0x61add5c21d065c, 0xcd9b2c6491244205,
   0x60cf164190a60c, 0x5ecec499dc8a08, 0x5f2ce51a48b01b, 0x6970e78acd220c,
   0x60cc85999c7a29, 0x68ef66b28d182e, 0x5ecf4501f0a213, 0x65116519dcb630]

def area0 : Nat := 0x300e53b322c4d60002d6f125d57b16ad5b206ac58e375ed8b0e3850b106408a16bc4d3872069b9bec1d014ae48d1e2c18f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x67f16789905211, 0x68cf673a90d64e, 0x68ece632306a30, 0x69716873d17c7c,
   0x67eec439146408, 0xd19e2953514c601f, 0x65d255e2349410, 0x6551651a28c40a,
   0x68cec4a1e08a2f, 0x68cee49a48920c, 0x654fd5c234b410, 0x68efd6e250c845]

def area1 : Nat := 0x8730185000216b0d2c0c400003e5958e279863012c97f89d31008000530940910a4104530d1ee559051b46b11c45728500

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x66d1576248280a, 0x66505731906e2d, 0xca1faf06220cb630, 0x66cf44da306a0c,
   0x655255e1e8b20c, 0x680f67a2ecf411, 0x69d226aa8cf832, 0x655146a1e8b40d,
   0x650fd7820c9226, 0x602e74e8d45414]

def area2 : Nat := 0x447149044312d000007a05f616e004094a652d10884014044090ada09b20d80a6a00003fc2da19b12de0002c006b02

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,4,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,4,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F141

namespace Seven.GateStar.Bank

theorem r001044241 : AllLabels ⟨0,0,1⟩ ⟨0,4,4⟩ ⟨2,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs044F.fits Hubs241F.fits Hubs001N.sound Hubs044F.sound Hubs241F.sound true 2 Joint.F141.selected Joint.F141.complete

end Seven.GateStar.Bank
