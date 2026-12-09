module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs011FSound
public import Draft.Core.GateRowsData.Hubs415FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F904

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs011F.chart Hubs415F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x63ce2561d47801, 0x638e6551d47602, 0x6a71d550f80801, 0x63908541c47406,
   0x6a71d8e394ec3a, 0xca9cac0399540c04, 0x6a4e4569cc7c01, 0x5d28c250c43e06,
   0x6ab1a722b0e23b, 0x6a5338c3847803, 0xc3de4953b0f40602, 0x654cd5e28d2271]

def area0 : Nat := 0xd60f783fc2dd83fc2f50bf63e483520768b562f4015214502368bfabfc2df8bbe2f5abb6ae78b5006709368bda39488502

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6a2e2560f80e05, 0x6a8ee589d48006, 0x6a31a731d4e404, 0x5ecf2569d89002,
   0x65eb7482387c21, 0x644e54a9f47827, 0x6ab18571c87604, 0x6ab1b722a0ec01,
   0x5c0ae401d47604, 0x6632458238b014, 0x680f6719d8883c, 0xd5a3acc4a9e0e605]

def area1 : Nat := 0x28249098c247983a444921646101c434790282418a08242081e36c01f61e98a3a2eb8ea63ec82e6288822826b084e34000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xcaa3af0732ac8203, 0x6ad1872aa4e63c, 0x6ad1956ab0e03a, 0x681224a9d49820,
   0x6551e71af8fe44, 0x6671a4e234941f, 0x6631a83399602f, 0xc1de0bc1e8803610,
   0xcc634b03b1100401]

def area2 : Nat := 0xba0c000e23fc83a4180008a08008f00c000d414000be0e883d637084982138c80004001a1000000003080000921000338d

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨0,1,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨0,1,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F904

namespace Seven.GateStar.Bank

theorem r004011415 : AllLabels ⟨0,0,4⟩ ⟨0,1,1⟩ ⟨4,1,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs011F.fits Hubs415F.fits Hubs004N.sound Hubs011F.sound Hubs415F.sound true 2 Joint.F904.selected Joint.F904.complete

end Seven.GateStar.Bank
