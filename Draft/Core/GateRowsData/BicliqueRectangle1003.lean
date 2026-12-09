module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs121FSound
public import Draft.Core.GateRowsData.Hubs134FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1003

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs134F.chart Hubs121F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x31d722ace401, 0x356722ac7202, 0x3568e9c87204, 0x3568eaace839,
   0x3568eb91563a, 0x69f074d9e44210, 0x6109e401886e07, 0x356559c87a00,
   0x6ad1d6a2aca231, 0x63ae46e1bc1c02, 0xd0646f6519b8aa32, 0x31d722b8720e]

def area0 : Nat := 0x96d569a0a344ce1efc1f113fa09b431c4fe12d405802f07bf96d579b3b345cf1eac5f917fa59f431cd6a16d477904b03ff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x66d0f792c0400a, 0x68324759c87626, 0x6a2cf591889440, 0x63af2641d8c847,
   0x6ad248a9c88e0a, 0x65cea6da44520e, 0x610e967ab10031, 0x6acad562150000,
   0x67133722ac0401, 0x6aceb6aaac7a3a, 0x67d318ea38e432, 0x68d244d9e4aa02]

def area1 : Nat := 0x5b2193967e12014a65db86e0493010442996fc1b283681b698ee01a14d859e004a29a024c0105358042000008214f643a

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x66cfd792e4f204, 0x648b9589e47614, 0x3518eaace400, 0x350722ace439,
   0x356729c87200, 0x3568eb58d647, 0x339722e4e439, 0x6ad12840e40802,
   0x63ab24e1c80801, 0x68324759c8400a, 0x6acc85dac48e39, 0x683157928caa01]

def area2 : Nat := 0x56fc4109661027058904107a01001378120058504184a409e82f589aa23c444a28e041828209ac1368e732dc04802d0014

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x666dd63a510e1c, 0x62ccf6321cb80e, 0x5fee4391548203, 0x672eb55a387a03,
   0x664ea6fa006a0e, 0x6712887bc8aa14, 0x63af24c9e4e408]

def area3 : Nat := 0x1004086800c0050000101d2460030400000000048012400008420100040000400080104028000040000080200004008000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨1,3,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨1,3,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1003

namespace Seven.GateStar.Bank

theorem r004134121 : AllLabels ⟨0,0,4⟩ ⟨1,3,4⟩ ⟨1,2,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs134F.fits Hubs121F.fits Hubs004N.sound Hubs134F.sound Hubs121F.sound true 2 Joint.F1003.selected Joint.F1003.complete

end Seven.GateStar.Bank
