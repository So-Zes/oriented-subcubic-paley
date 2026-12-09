module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs140FSound
public import Draft.Core.GateRowsData.Hubs214FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F346

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs140F.chart Hubs214F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xcb1f4e3490e42001, 0x659116d2245817, 0x604e35daa8ea39, 0x632e2341047800,
   0xd3a270271a58c03e, 0xd4a691672b18de26, 0xd5636f473b393479, 0x65cdf6bb051003,
   0x68b02791c4c010, 0xd35cadf63a810005, 0xd2a04d73c994a001, 0x6ad1b54a4c702c]

def area0 : Nat := 0x10600004005aee502b4731dec0000000a71d1fc0001dfc8c43bd80004977ade50036df00040000840000d35c00029de6ff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6ab1154a08b23e, 0xd52190871b0d4c67, 0xcb216e2301404017, 0xcb238ec391241004,
   0x6670b7135c4005, 0x5f4d254924702e, 0xce616cf300ec6e03, 0xd35bed74b1c44810,
   0xd5268e471ab8e636, 0xd563311731947c39, 0xd1236c938990a02c, 0x69ab2389bc2006]

def area1 : Nat := 0x510a422c43501590047ff61b400044340001dd503d000141a34da21ac47912e90d4a72bdd00002100434248aa3a94f912e

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6691c76258d016, 0x6551154a8d143e, 0xd1a68e3571a4580e, 0xcba170271320ca60,
   0xd2a18e2609c43410, 0xcd236f2571648c45, 0xcd2511976248d21b, 0x610bf280f01003,
   0x5d6aa50924702f, 0x69505791e4ea37, 0x67f0c4f19c802e, 0x6671c4b1d49a16]

def area2 : Nat := 0x47d600280438ee0000800a5ac00021a20032084840e7f61b10000862000184520ad25e4240000000184d08e90460240873

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x68ac75f9d46c24, 0x6950c609947801, 0x6a8f471a848e26, 0x6a508731a49227,
   0xce5c6df4f1905a02, 0xd5622ae4620cf455, 0xd5232d7491244004, 0xc6dac9a3b188a02f,
   0xce6289e439806403, 0xd11faa14491c580c]

def area3 : Nat := 0x6a06aa000056a0010000063040005ac0000610000000028a41080000000462000010e0428000042880204000004108000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F346

namespace Seven.GateStar.Bank

theorem r001140214 : AllLabels ⟨0,0,1⟩ ⟨1,4,0⟩ ⟨2,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs140F.fits Hubs214F.fits Hubs001N.sound Hubs140F.sound Hubs214F.sound true 0 Joint.F346.selected Joint.F346.complete

end Seven.GateStar.Bank
