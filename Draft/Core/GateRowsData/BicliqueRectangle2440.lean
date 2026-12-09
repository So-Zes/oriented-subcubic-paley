module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs124FSound
public import Draft.Core.GateRowsData.Hubs434FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2440

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs434F.chart Hubs124F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xc05f2d63591c5224, 0x5ecd666b0d0615, 0x690f23e1186407, 0xccd708732170a219,
   0x618c03210c2a0c, 0x68cf1431908a18, 0xca22d0d759acc85e, 0x5a89447128560d,
   0xca20ccf62a289c4a, 0x59ca33e17c6428, 0x6910152190862a, 0x5fadb6420cb430]

def area0 : Nat := 0x4308084020a5a2000000086381c2128a5ba02201a5128818b866d0c784244bd000042200001cb1298491966648796a8409

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x66d3390351704a, 0x66ccd51a588c22, 0x69cfa65b14fe45, 0x68d0667af0f06c,
   0xc05cea4519fc2a07, 0xd19e277321684a0e, 0xc05b694471285216, 0x62ad667230f25a,
   0x6652251a00b052, 0xd2202fd4610c461c, 0xd3e2ac853a4cf807, 0xcc9d2d64a200cc61]

def area1 : Nat := 0x2441006c0000432828a12c000006a00004a206bc05a4000045110c198c104446692d343c46380b5906002812c614950d

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xcda46f85aa288e08, 0xcca2adc5ba651c10, 0x6950f668c84622, 0x67f15842e11a51,
   0x662f04a21c3e1a, 0x68ef866a288c30, 0x651167cbad3a47, 0x656ff781e0b408,
   0xcf6570675a6cc220, 0xb3d62944397c8e13, 0xcc98cb8471445a27, 0xd3e1ccd520c86028]

def area2 : Nat := 0x124218e13b4000008404102045a50064091174c104000009100000000000d2632cc00000000001480c300200004162c883

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x5eccd519445e15, 0x65104671b48e1f, 0x69cee4ca5cf843, 0x663164a234ac1a,
   0x6970c6719c9c43, 0x5cea44d9f06422, 0x650dd5e238801f, 0x6910e642e0d613,
   0xd1a64d64a2384a08, 0xca20cfd759383210, 0xd3e6d233f8c84018, 0xc561ecd5b9906008]

def area3 : Nat := 0x49000209b410257800010ca00030da802208e128800090ace514200000000048002100c2129029c9a400801088a21

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0xd1240dd530c85227, 0xc59acb5358d43410, 0xd1a51226b270501f]

def area4 : Nat := 0x410000000000096c800000000400000000002000012004800000000000000000000000000000000000000000000000000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,3,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,3,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F2440

namespace Seven.GateStar.Bank

theorem r034434124 : AllLabels ⟨0,3,4⟩ ⟨4,3,4⟩ ⟨1,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs434F.fits Hubs124F.fits Hubs034N.sound Hubs434F.sound Hubs124F.sound true 2 Joint.F2440.selected Joint.F2440.complete

end Seven.GateStar.Bank
