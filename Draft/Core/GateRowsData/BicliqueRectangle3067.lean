module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs134NSound
public import Draft.Core.GateRowsData.Hubs151FSound
public import Draft.Core.GateRowsData.Hubs343FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3067

def table : Masks.Tables := Masks.Tables.stored Hubs134N.chart Hubs343F.chart Hubs151F.chart
abbrev Covered := Masks.Cover ⟨28,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x34f843756415, 0x651087230d0055, 0x690eb67a750040, 0x33a80a750055,
   0x333843c96423, 0x5f4f2721e4aa0e, 0x341792750040, 0x6acdc5c2388007,
   0x667017d2c8aa23, 0x32c922910055, 0x6491d67a58f240, 0x6ad3375a59000e]

def area0 : Nat := 0x5fc8f8b3fc57f96fe57f15665bf96be10a96fccffb3fc17f21fc0bb96fc5590000000926c0bb976e4bb21fe49b96fc000

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x675086eae50061, 0x3488b3c93a40, 0x690fc792dd2c40, 0xd51f4a43c99cc455,
   0x34f8b33d7264, 0x67f1d75a00c20e, 0x62ceb6b2590040, 0x33a9233d0055,
   0x34f843c96479, 0x31667ae4f240, 0x301792909c07, 0xd06489d359549446]

def area1 : Nat := 0x129040300001ea00001ea05ac69b07281eb05ac1ea000000007f440300000cf12447cb15d0491073c5f51bd45f5033c39b

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xd21f8f24b228c455, 0x34180bc92c40, 0x34f9221c641c, 0x34f642c89c0e,
   0x658a4470c8380e, 0x658f25caad0040, 0x6772476b912c40, 0x694fa5e2388e1c,
   0x610cf591e4c20d, 0xca1f4e367ad8fe59, 0xb6d488a3f9708607]

def area2 : Nat := 0x152d14a0000908800043185280002422d3980000da0480900017f000000065bc000000017f000186704200009000400

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,3,4⟩ ⟨3,4,3⟩ true 1 &&& exteriorArea = Palette.area ⟨1,3,4⟩ ⟨3,4,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F3067

namespace Seven.GateStar.Bank

theorem r134343151 : AllLabels ⟨1,3,4⟩ ⟨3,4,3⟩ ⟨1,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs134N.fits Hubs343F.fits Hubs151F.fits Hubs134N.sound Hubs343F.sound Hubs151F.sound true 1 Joint.F3067.selected Joint.F3067.complete

end Seven.GateStar.Bank
