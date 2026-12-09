module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs113NSound
public import Draft.Core.GateRowsData.Hubs343FSound
public import Draft.Core.GateRowsData.Hubs505FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2887

def table : Masks.Tables := Masks.Tables.stored Hubs113N.chart Hubs343F.chart Hubs505F.chart
abbrev Covered := Masks.Cover ⟨28,14,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x33a8b3ac8015, 0x32c64274642a, 0x3486ea91005c, 0x30f6ea910e47,
   0x33a4d238640a, 0x69101792591c37, 0x6590175b114855, 0x6690668abd3c4f,
   0x34880b75505c, 0x33a923ad3a87, 0x31664258c823, 0x34f83298c815]

def area0 : Nat := 0x863659d1044c0ba42ec8b367e59db22ed0ba22cc13165418502285ab122e5ab26a2ca90000128022a529222040302201aa

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x65111742250234, 0x6910174a90d031, 0x34f6eb011c5c, 0x30f72258c815,
   0x2f260190640e, 0x690fa521e48e31, 0x6751980b253a4d, 0x33a8b290d05c,
   0x3016ea910e40, 0x34f792748015, 0x32c6eb006415, 0x3457eb208a15]

def area1 : Nat := 0x542450fcc3c000000010800010024008000542450ccc3400bfda45a4ada80a0d2ad50410025a644100a0d418504eda4be8

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x666cf5ca38d65c, 0x668c94a240ba44, 0x69f0f60188a249, 0x3164ea008e2a,
   0x34a80b59005a, 0x34f7d1c86423, 0x3164ea00802a, 0x30f471546423,
   0x33a6a338b815, 0x316439448a2a, 0x33a80b3d3a5c, 0x33a8b3b93a47]

def area2 : Nat := 0x724c6950210fb5b68c0001a5c0000a46da3000029162186916008ace600c00000008820c2000000040006208ace6008eee

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x33a8b2751c54, 0x33a8b3ad3a77, 0x32a8fa90d04e, 0x301771ccd04e,
   0x691016db512c92, 0x61ea3478c82a00, 0x695016b3117237, 0x69f0179290ee38,
   0x69f0163aa14831, 0x6910152180943b]

def area3 : Nat := 0x42000000000000000000124c0810000c22000c081020c0011000c2200040001040081

theorem checked3 : Covered area3 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,1,3⟩ ⟨3,4,3⟩ true 1 &&& exteriorArea = Palette.area ⟨1,1,3⟩ ⟨3,4,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2887

namespace Seven.GateStar.Bank

theorem r113343505 : AllLabels ⟨1,1,3⟩ ⟨3,4,3⟩ ⟨5,0,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs113N.fits Hubs343F.fits Hubs505F.fits Hubs113N.sound Hubs343F.sound Hubs505F.sound true 1 Joint.F2887.selected Joint.F2887.complete

end Seven.GateStar.Bank
