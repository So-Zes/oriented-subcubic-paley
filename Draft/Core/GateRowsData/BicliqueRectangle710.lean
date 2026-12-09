module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs113FSound
public import Draft.Core.GateRowsData.Hubs144FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F710

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs113F.chart Hubs144F.chart
abbrev Covered := Masks.Cover ⟨7,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a33f54606, 0x319710f06005, 0x6a8db388a00a01, 0x319551d8782f,
   0x34653934701a, 0x31c71ab8ea62, 0x355a3465e4a3, 0x3526c99ca23b,
   0x30078b886018, 0x2d4288f8501c, 0x35280264e003, 0x3047136c7c28]

def area0 : Nat := 0x9ed8c026800484aeca41080080001a00000fed8000da4a5a4866356df6d7d208821d28fff71050002b680003fedeff40000000000000000000000000000000000000000000000000000de6fed7799ffffff6e759ffffacd1903ff9bf6ffedffefd0b0000000000000000000000000000000000000000000000000bffb5edffdd5e4eda3fe3fffffc51b86b68ffb3fe5c6df5e6de6fe57799fffffe6e719ffffa8d1003ff99e6ffedffefd0b

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x31c55a9cea31, 0x331711c47c26, 0x356518f02e05, 0x342803505207,
   0x2d96a2cd0a61, 0x31a7199cc23c, 0x31b57218ea5f, 0x3558f471886a,
   0x2ae4f214a205, 0x2e33919cc23c, 0x2cf389446e29, 0x2e15517c5006]

def area1 : Nat := 0xff9d98ee63b5385849b484631102fda00106f30b8e8634594461118424214105841b4842101006d2000067300000610594cd1731cb42ed9f7dc2fdcc633e72fe3d5946db02088426217f29ff9fe67b52d6bccbcbc7373b3dca501165b09860003697

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x347552186004, 0x2aa388f05003, 0x352339443006, 0x31e3a97c3007,
   0x1a33f5d8a3, 0x2a22d0f06028, 0x3558cb6c700d, 0x354711c43006,
   0x32c399847828, 0x35289310ea4a, 0x1a33f54649, 0x31d519f8ea3c]

def area2 : Nat := 0xcf41c406101430e90051096c184051435b0000012000005a09009ca274805208008520c20800014800009088000da0800000000000000000000000000000000000000000000000000005cb32437355e97df5ff3ff3652417a5ff9fb4dbed16901ec8000100000014110001611d264000584759900016910000000b0ad72604004948085590e66c3001242d9bf4ac0000000000df69ce27591db6e909d38f7e984077dbfbef4a8960fb09de0

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x31d622a41a05, 0x31c4b1843005, 0x3528e3c4e006, 0x2f053988a230,
   0x31971370ea3e, 0x3155626ce02f, 0x3484d1d4ce18, 0x353a92b8c451,
   0x3557eb1158a2, 0x35571b6d5c86, 0x2ee4c9d4be18, 0x354631dc7c28]

def area3 : Nat := 0x8a69d0466a9e9a0883d26a2280086ea88820000000a6298860001084400041010401044311094000000000010c440000008001ea548004b0f8c41844313cb50002c2100010c44000430308108448004b0f8c01844311094000000000010c47d80430bae9d04eef9f9e8edbdb6e63ab9a7ee8d961651d96bfa988690074813b0ec831f102c67304fc03a0c00019040001007c87

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x31c80a9d3c31, 0x3195397c3002, 0x3547fb6c5001]

def area4 : Nat := 0x965080060100000400410800000000000009650c00fe50000000329208001008008510400329200021000003f92000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000220080000510000310800000000000510000210800020089653a9268101008408510c00329200021009653f92fe50000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨1,1,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨1,1,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F710

namespace Seven.GateStar.Bank

theorem r002113144 : AllLabels ⟨0,0,2⟩ ⟨1,1,3⟩ ⟨1,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs113F.fits Hubs144F.fits Hubs002N.sound Hubs113F.sound Hubs144F.sound false 2 Joint.F710.selected Joint.F710.complete

end Seven.GateStar.Bank
