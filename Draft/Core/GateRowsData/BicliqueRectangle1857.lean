module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs112FSound
public import Draft.Core.GateRowsData.Hubs401FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1857

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs401F.chart Hubs112F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6a918571d87614, 0x6a518729d85818, 0x6a67d3a9681a04, 0x63cf3719f02601,
   0x31a71ab0e23e, 0x6a0e5552a0b00d, 0x6691e79ba07420, 0x6a71972aa8360b,
   0xcca32a8451d83c0b, 0xbcdc4ad541c47c0b, 0x6a6ad408f80602, 0x632e2569d8602c]

def area0 : Nat := 0x401c03124e58f1a0c092000318f1e6f10db42ed0b186c0000c0000002280821a0e19a100408a0e6a109142c4011828100

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6a91e711c0783b, 0x5d0e7549d07606, 0x6a519569cc781f, 0x69505732b0f473,
   0xd0dfca548934300b, 0x5c4ad491207601, 0x6a0e13a1187406, 0x604e54a1e0ec3b,
   0xc69527539980981a, 0xd49cce356245102d, 0xcfe651e6d34c7a26, 0x3528dab47c01]

def area1 : Nat := 0x12c03ac1040208040000092dc5000042514028200216402885846c03194410104024039088501000098000025034d04cc1

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x69d368caa0ec02, 0x6a919569d84c1e, 0x634ac3c1c47a30, 0x632e0569d8e23c,
   0x630b03a8ec5c0a, 0x694e2561d8da60, 0x6a0ec531d8780a, 0x6a13f8e398ec3d,
   0x632f0572b4ec3b, 0x6ab1c540f07401, 0xc6d5c903a9200801, 0x3438f1c0762e]

def area2 : Nat := 0x10000028e600000003089c434010ca2518600000000000501263000804020080001001c43411048071071212c2c0000108

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x5e2ad2b8f83e02, 0x632e1569fc7c02, 0x6a51e70aa0b406, 0x6a919540f4280f,
   0x638e5482307403, 0x6a0e33a1206e05, 0x650f072a98ec3b, 0x63cf86faa0e80a,
   0x6a2f0712b0e628, 0x63cea71aa0d404, 0x634e648118480a, 0x65ee3541d84814]

def area3 : Nat := 0xeb6c08200000c00422526024c10c4b44000c430ca2586408200003d0801042084300000002090801000000000000004760

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x66d18732b0420a, 0x5cabf448e03014, 0x6871c3b9d87a2c, 0x5fcee72aa4e627,
   0x646e65b9cce03b, 0x6a91a732a02e13, 0x6952172ab0760d]

def area4 : Nat := 0x4a08000002000000004421280420100040000000e00220802

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨4,0,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨4,0,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1857

namespace Seven.GateStar.Bank

theorem r013401112 : AllLabels ⟨0,1,3⟩ ⟨4,0,1⟩ ⟨1,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs401F.fits Hubs112F.fits Hubs013N.sound Hubs401F.sound Hubs112F.sound true 2 Joint.F1857.selected Joint.F1857.complete

end Seven.GateStar.Bank
