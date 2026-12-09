module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs114NSound
public import Draft.Core.GateRowsData.Hubs242FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2897

def table : Masks.Tables := Masks.Tables.stored Hubs114N.chart Hubs000F.chart Hubs242F.chart
abbrev Covered := Masks.Cover ⟨392,1,33614⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd05f4ce4f21cc855, 0x1a0c91d6e66e291004a, 0x196405e4e05ca00b250, 0x19acce48f250a78f231,
   0x1aacb236eb4ea38800c, 0x1a93f1baca4f258ea40, 0x1aac622ccf542386422, 0x3339742166642891c501c]

def area0 : Nat := 0x17284a910e0549100c48017ec40110000c30708498000000016d810816701f4106000204040001004401000010b04901b6

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 392) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x19d455d2c2328701c05, 0x35696421c096401d4aa39, 0xd062cc84b1e48007, 0x1a643d94c85e2380e02,
   0x1aac599eae4b2388e22, 0x35295421c4b2379a8ba47, 0x34296459f4cf549c4ba3e, 0x3559644de4ce509e8a236]

def area1 : Nat := 0x1a016a06a00d800a000207fc0420368168000013004a4000031048d00205c214405a31220000162800000240000000000

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 392) hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x35299bb964803a9287c08, 0x1aa44d9cb2378d83817, 0x199c61f4d6601e47636, 0x32c8ebe9c6cf591e4e438,
   0x34c8f459bad44f1e4ca40, 0xce9f4cf5c990aa1c, 0xcb226f25ca0cb832, 0xd21f4ce522791c55]

def area2 : Nat := 0x2e40480044148000410107e801804040000060188028000100c002a00401f9008400201000db0000128025800000c4000

theorem checked2 : Covered area2 :=
  Masks.Cover.product (Masks.Product.column 392) hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1a44919eb9469848e3d, 0x1a0be99cb95426cb807, 0x19acce38d761990501c, 0x19d46df4eb572008e11,
   0x1a0c21d6aa4e9384407, 0x3337d3c9c8ab4b1c0803e, 0x34fa0435d6d450a007836, 0xd2248c85ca591c47]

def area3 : Nat := 0x19004a7100486a020020a21bc0a40000860110422a01100020aec3180254008001039a008010000840000000218025029e

theorem checked3 : Covered area3 :=
  Masks.Cover.product (Masks.Product.column 392) hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0xd06590175ae51c32, 0xcea48f24b1ac3807, 0xd0648fa75a90c847, 0xd3e1ef24711c8007,
   0xd3a48ca50a009415, 0x19549234f271a850047, 0x1a6459949b250700e03, 0x1a648a2cfa7a284f232]

def area4 : Nat := 0x1004201170e6c249004039b4000004002804802691180421009200e00580020218092200000000000860000092a0b8000

theorem checked4 : Covered area4 :=
  Masks.Cover.product (Masks.Product.column 392) hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x1a9441ae9e3b9006c0e, 0x192405ba9d471147c1c, 0x1a1505f4e94f238aa4a, 0x1aad0648ce61a248010,
   0x19abe99eb9549743804, 0x1a7c61f4eb519e8a007, 0x1a0cb248eb50a390032, 0x1a13e99e9b449e4a845]

def area5 : Nat := 0x5800400528549002004013a81480000401000000000801c810d0000004004000084420000400000000000004401080000

theorem checked5 : Covered area5 :=
  Masks.Cover.product (Masks.Product.column 392) hubs5 (by decide +kernel)

def hubs6 : List Nat :=
  [0x1a0c55f8fa5ca391240, 0x32c7030972702e1542e03, 0x3337aba5aeb047188c23d, 0x34296405d6a14b200ca5d,
   0x33392421bab2439c0aa38, 0x341923ada8a1401d0aa3a]

def area6 : Nat := 0x200000000000200000000280000000000000000000080002488526044810204181020408000000000034800000000427

theorem checked6 : Covered area6 :=
  Masks.Cover.product (Masks.Product.column 392) hubs6 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| (area1 ||| area2)) ||| ((area3 ||| area4) ||| (area5 ||| area6)))

theorem complete : Covered exteriorArea :=
  ((checked0.join (checked1.join checked2)).join ((checked3.join checked4).join (checked5.join checked6)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,1,4⟩ ⟨0,0,0⟩ false 2 &&& exteriorArea = Palette.area ⟨1,1,4⟩ ⟨0,0,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2897

namespace Seven.GateStar.Bank

theorem r114000242 : AllLabels ⟨1,1,4⟩ ⟨0,0,0⟩ ⟨2,4,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs114N.fits Hubs000F.fits Hubs242F.fits Hubs114N.sound Hubs000F.sound Hubs242F.sound false 2 Joint.F2897.selected Joint.F2897.complete

end Seven.GateStar.Bank
