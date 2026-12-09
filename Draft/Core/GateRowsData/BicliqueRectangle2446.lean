module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs250FSound
public import Draft.Core.GateRowsData.Hubs434FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2446

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs434F.chart Hubs250F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x5e4e7641f0a631, 0x68d0d672389240, 0x68cfd63118220e, 0x67f1267b391430,
   0x5e26e311548c32, 0x602dc53a391408, 0x60ecf58a28c247, 0x699235f258d40e,
   0x34e7fbc08e20, 0x6970f7d3590a07, 0x65915793b93654, 0x69ed45d98c6007]

def area0 : Nat := 0x2120000000229b0020a9b92f80000a2a6bafae8000a33a8cba08884c000377dc017f2fb9ec401b49b40ce83c804d94fe7f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x347759a88e13, 0x5aac4461e4c85a, 0x2eb53a38a20d, 0x68d2267a288e30,
   0x5f4d4419606007, 0x5faeb4ca00c617, 0x670c74aa00c251, 0x640dc4e1148028,
   0x65d0e5928cd628, 0x68cee4c9e4d40e, 0x610ff6e2006c0d, 0x5f0f24d94c6a28]

def area1 : Nat := 0x231810402c0bac22194f444108b22eb90002b510946ff97f40a6d51d0000525000000044b0000049000010450200efd71d

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6551267a28d437, 0x620dc5b990c40e, 0x68cf24b234f210, 0x6650e6b2d51c28,
   0x61ef0429541007, 0x69d06619ac9247, 0x2fa6628d0a4c, 0x30b672d51c45,
   0x670eb53a00c85c, 0x68f1267b210e47, 0x69cf667ac96018, 0x67d0f63144500e]

def area2 : Nat := 0x2090c400006b0000210a7bd00418aeacba062d6f49a2c00000070810002957045104130c01540000d3047340003083081

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x657156ab18f230, 0x68d0b631b8300e, 0x69aa33194c5007, 0x67afa6b2dcc808,
   0x6510475a00c209, 0x61ec7539b8aa33, 0x6510675a288e35]

def area3 : Nat := 0x10f500000000204000000009000010040000000000400400101b500024b0021201812901b59090000000a505

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,3,4⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,3,4⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2446

namespace Seven.GateStar.Bank

theorem r034434250 : AllLabels ⟨0,3,4⟩ ⟨4,3,4⟩ ⟨2,5,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs434F.fits Hubs250F.fits Hubs034N.sound Hubs434F.sound Hubs250F.sound true 0 Joint.F2446.selected Joint.F2446.complete

end Seven.GateStar.Bank
