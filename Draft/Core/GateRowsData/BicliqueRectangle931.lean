module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs044FSound
public import Draft.Core.GateRowsData.Hubs121FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F931

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs044F.chart Hubs121F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x624e96ca447e0d, 0x666f958a44801f, 0x61ec853a389c08, 0x651086e9849e07,
   0xd1e36994711c4e01, 0x5f6cb55a00c003, 0x68324641e4a60a, 0x6671c722ad0e01,
   0x68f3d923ac9e0f, 0x666ad49a44b00e, 0x6630f589a0aa20, 0x656f075aacdc14]

def area0 : Nat := 0x100852a0480000034800012905f6068849007a85a6120850902085e3100c00106a800010a45ea10844bf102c408122c521

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x630c44ea009806, 0x5d4cf489007a02, 0x66b1a802c8b80e, 0x6ad517dac4b007,
   0x6acf86a9608e21, 0x610df49a007e27, 0x6630875251000d, 0x664ff759909047,
   0x662c9539e4aa1b, 0x6551064a44aa1e, 0x672f2501e4aa0f, 0x674f05598c3803]

def area1 : Nat := 0x820c00002080000000628000408818a42000a3808500040c20424000000a4af104451d000811586b9405000451f4438083

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xcda64c8589545c01, 0x356722acaa2f, 0x596b2391709204, 0x66308749304e1c,
   0x682f25c9904206, 0x65f24721e47614, 0x666e443940802c, 0x63add591003c02,
   0x67314791e4aa1e, 0x63ae4471b86806, 0xcf5e4cc3a9a0aa05, 0x356762ad0000]

def area2 : Nat := 0x10865b70ce01a0041c36016881210c20104110a441000300d00000000040180164145004805101628084020b00d

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x3086ea1c721c, 0x608eb55a08c83d, 0x6accc642c4e647, 0x66d0f792dce202,
   0x68324641541405, 0x6630878ba42a06, 0x6accf4c2207e06, 0x68323589541004,
   0x674f54ea1c6a1c, 0x68eeb601ac6420, 0x68f04791e4682f, 0x69f074d9e44210]

def area3 : Nat := 0x82690c7092200c0a2842400302840ab000e1aa10ef836a42110040000db0348000000000411600c9001000801044140641

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x5ecea611e4680b, 0x698f24a9a0980f, 0x6ad0867a1c1e01, 0x5bedd5921c802a,
   0x671245c9e47c14, 0x63d14642388e2e, 0x61eeb5aa38dc32, 0xbc96e823c8f86806,
   0xc8dc6c93c9548203, 0xc41acb93c8f40c03]

def area4 : Nat := 0x4200004100000d16608b00010510309408c526000040b0010000000020000000000020000000000000000080000201000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨0,4,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨0,4,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F931

namespace Seven.GateStar.Bank

theorem r004044121 : AllLabels ⟨0,0,4⟩ ⟨0,4,4⟩ ⟨1,2,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs044F.fits Hubs121F.fits Hubs004N.sound Hubs044F.sound Hubs121F.sound true 2 Joint.F931.selected Joint.F931.complete

end Seven.GateStar.Bank
