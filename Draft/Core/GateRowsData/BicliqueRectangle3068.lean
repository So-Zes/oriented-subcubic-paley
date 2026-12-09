module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs134NSound
public import Draft.Core.GateRowsData.Hubs205FSound
public import Draft.Core.GateRowsData.Hubs343FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3068

def table : Masks.Tables := Masks.Tables.stored Hubs134N.chart Hubs343F.chart Hubs205F.chart
abbrev Covered := Masks.Cover ⟨28,14,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3516e1ac2a14, 0x350963f5909d, 0x34e8d375425c, 0x353a0c3cc432,
   0x32b7eb987a2a, 0x3488b274e856, 0x34e8ab858064, 0x35180b71506b,
   0x35387b718664, 0x2ac451384618, 0x33a8c455484f, 0x34f62274e42c]

def area0 : Nat := 0x66008a562c50b0640f4b1c0118b1d2c798366c18a066850b1e08d87462c000300c7d81240d875674d9f1f287920611f4b

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3468b4355064, 0x31e70a750e4a, 0x69101549d0d636, 0x31a6b1845421,
   0x34e9d4614632, 0x315521a06423, 0x34687b00c816, 0x348702747a04,
   0x69ce3561384601, 0x31865291144e, 0x3488c2b1144e, 0x3466e2b10e4e]

def area1 : Nat := 0x800850500000c4900c0c44a644014b372df88280c480080004804208944619312412010828618864c00248052999e6f711

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x318622906428, 0x34e8f3853a4c, 0x33687b90da32, 0x2e561a1cb843,
   0x2fd73290a223, 0x34f71ab0d64e, 0x34a642913434, 0x3486e2a0d636,
   0x34f7eb21802c, 0x3488c33d4c32, 0x3408f300e831, 0x6a0fd6b2ad3a8a]

def area2 : Nat := 0x9084000000000008a0920b92c1602200000bba6421b92e480e23000088ab40d2ea20020580aa8f4be22aaaaa002c032882

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x6a9488caa93a36]

def area3 : Nat := 0x4000000000000000000000001

theorem checked3 : Covered area3 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,3,4⟩ ⟨3,4,3⟩ true 1 &&& exteriorArea = Palette.area ⟨1,3,4⟩ ⟨3,4,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F3068

namespace Seven.GateStar.Bank

theorem r134343205 : AllLabels ⟨1,3,4⟩ ⟨3,4,3⟩ ⟨2,0,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs134N.fits Hubs343F.fits Hubs205F.fits Hubs134N.sound Hubs343F.sound Hubs205F.sound true 1 Joint.F3068.selected Joint.F3068.complete

end Seven.GateStar.Bank
