module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs114FSound
public import Draft.Core.GateRowsData.Hubs234FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F489

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs234F.chart Hubs114F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x352722ad5239, 0x346391841803, 0x2e3451c87c28, 0x68d191e8800c05,
   0x31d711e8e403, 0x2e43c8e46c05, 0x3568ec6d563c, 0x35454a48e428,
   0x31c7a3914606, 0x2f2391947203, 0x3528cbb1c818, 0x195c555469]

def area0 : Nat := 0x57705b5145c4b59a785940eb25bf92dc59b966c729967c28ac73759f12ef4991ef259c8e379cfe73e7bfe7fe6d7975e3af96fe4af16bc5bf980e5a796bfdfba62e7bfb68f6df974a385e5aedff926fdff1a6e5c79a255dc16d451712d669e16503ac96fe4b7166e59b1ca459b0a2b1cdd67c49bd2647bc167038de73f9cf1efb9ff9b5c5d68eba5bf92bc58e16fe603861e08bf7ee98b1eeeda3db7e5d20a0796bb7fc49bf7fc69b0718288

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x352558f05002, 0x319763915c72, 0x3337235d5675, 0x3527d395463c,
   0x2fd722282206, 0x346549647205, 0x6a8e6518400c03, 0x1ab2a87803,
   0x32c80bf5c4a9, 0x3568d9d47c18, 0x3368dab87031, 0x355722a4e630]

def area1 : Nat := 0x1bdc3fe8668b78e6fd1b796d84619ffe09208471bb5ef9dad0b5d18d046084466b12ff9658243063418e041319d0f3cc9200027ef9288000e660ffeb20844116d6092084399a5a3edbb119436cafa8b6844a537d45ac6f70ffa19a2de319e46de5b611867ff8248211c2497be16902d74634118211118c4bfe596090c18d0638104c6743cf32480009fbe4a200030983ffac8211045b58248210c66968f92cc4650db2bea2da10094df4043

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x3538ec71caaa, 0x2fd711d46006, 0x3528ca8c7206, 0x19eb1d143c,
   0x3566220ce218, 0x354829a86e05, 0x18cb895c05, 0x3368c1647803,
   0x2e4519541806, 0x3555daace403, 0x1aa3e1a49b, 0x352954347228]

def area2 : Nat := 0x33504c50000a52d63fadf4004c201002012203ad2c31780003350000004211efc7e8dd8864ce733118c68c71bfe125000000004410002012f08da35484444331000000963ed6bb7d211131cc450002848d0274a5c004cd49734192125c5c706d0125308050c974a09a308255b8640cd4043010b177cdff2752195339e58de73e54967985968430000110618b802fdaf248a1b5110e508104608ff33c58484344c79264109926452196b41b0

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x31a7638ce230, 0x3548e8e04000, 0x35494c799ca9, 0x3528cbed5a45,
   0x32c8cb515c32]

def area3 : Nat := 0x900c400100000000000000000000102240b00000000000000000240b9020000000000000000001000000000000000000000000400100400000000000000000900c40100000000000000900c408902c0000000090000000000000000260800230800000000980a2828a0864080000000000008000820a1b2308000231000823108da690c082000080000008c40a08a13210800000000006904aca694c8c2000000000000000000e49

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨2,3,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨2,3,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F489

namespace Seven.GateStar.Bank

theorem r001234114 : AllLabels ⟨0,0,1⟩ ⟨2,3,4⟩ ⟨1,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs234F.fits Hubs114F.fits Hubs001N.sound Hubs234F.sound Hubs114F.sound true 2 Joint.F489.selected Joint.F489.complete

end Seven.GateStar.Bank
