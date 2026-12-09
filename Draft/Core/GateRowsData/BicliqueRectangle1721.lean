module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs131FSound
public import Draft.Core.GateRowsData.Hubs212FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1721

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs131F.chart Hubs212F.chart
abbrev Covered := Masks.Cover ⟨2,196,33614⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a7455b2a7502306631, 0x195350d45b298c03401, 0xd2e1cd53718ca62b, 0x1a852e2876370e86e19,
   0x18541de8e2561b8bc29, 0x19b4d1367c280c46025, 0x1873c14c9b42960a61a, 0x19c46a1cbf5e1b89a2d]

def area0 : Nat := 0x802a0080620598160898a120430816624923200000000208a1000000302808222080020000b0a000008200000000000000

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1a5c39cac65116c5e22, 0x1893797ea52d8ec520a, 0x34491b9daaac539a4520d, 0x19b45622f1379885019,
   0x1a24c9fee66f29d0c2d, 0x19b399b6d2561b8a82d, 0x18f455c2cd5399c5619, 0x1a8b557ab045964781a]

def area1 : Nat := 0x8209501000000800000000620401000000082081080208000420a50006120020012307140840016180000000600520c000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x18ab5d889b4d1685618, 0x1a9455ccd33b8f45214, 0x16ab258ca850240a625, 0x1a8d2e450b69270a61a,
   0x1a8461d4d54e1803604, 0x1aa5323ce264a7cc618, 0x1a9c5d84aa389a06a28, 0x1a8d1e00da5c1d85e1a]

def area2 : Nat := 0x1886900c000500c0028209086880810100000860804000802309920400000000080000000000000000a200900820000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1a8c55aa6e240a4360a, 0x1a9c4a1ad44c9d8dc51, 0x1a4c85bed55ea78f853, 0x1a1bf97a893b150581a,
   0x33185bc5468a4414c7c3d, 0xcd9fee1610d44a19, 0x1a5c5604f06a9e0b629, 0x1a3cae1c9a431d87402]

def area3 : Nat := 0x1000000000000004a104080200000000008248040100004019004402000000010800000820000000210834840000000683

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x17eb89b4ac441c0bc29, 0x1a3bfd6aa2459ccbe1a, 0x1a3c1a00db539787a29, 0x195c41aa9b319444a05,
   0x19fc69fee5511745a26, 0x199439b6d25f28d0a53, 0x1a3c398ea2502304a05, 0x1a3b1d5a9b218e85625]

def area4 : Nat := 0xc40400000024010400000000000080040000000000940000020004000827649248400000000a000030010002c410000208

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x1aac01aac63194c4a0c, 0x1a24e234e54d9a45a29, 0x1993c1d0bd529e09a29, 0xc5dfed556998b625,
   0xd1e00e9632a0ec2b, 0xd0dfcde5397ca82d, 0x195c39aaa7441a8b64c, 0x1a3b654a5d268ec5a29]

def area5 : Nat := 0x2010002000100a1006803000000000000001004000002110404000000000200000060a060000008200000002e020000000

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

def hubs6 : List Nat :=
  [0x19c30950a23196ca625, 0x17f395b4d253a145a1a, 0x1a8535fee63b13c3413, 0x1a5c39fad55aa18d25b,
   0x18d3553690298bc3414, 0x19b3a1586e298b44c21, 0x1a1bf97a76269184c1a, 0x1a3cda2ac43c0e85201]

def area6 : Nat := 0x800006000000000ca21000082000000000002008420804110006890002002101400590000080005c40120

theorem checked6 : Covered area6 :=
  Masks.Cover.packed hubs6 (by decide +kernel)

def hubs7 : List Nat :=
  [0x1a8c69c0a5298e0340b, 0x1a8d363cd24e14c340f, 0x1893c158a634920520d, 0x1a844e00a5488ec5216,
   0x1aad0d829c3e9d8ae1a]

def area7 : Nat := 0x400020000000200000804000000040100001080000000

theorem checked7 : Covered area7 :=
  Masks.Cover.packed hubs7 (by decide +kernel)

def exteriorArea : Nat := (((area0 ||| area1) ||| (area2 ||| area3)) ||| ((area4 ||| area5) ||| (area6 ||| area7)))

theorem complete : Covered exteriorArea :=
  (((checked0.join checked1).join (checked2.join checked3)).join ((checked4.join checked5).join (checked6.join checked7)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨1,3,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨1,3,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1721

namespace Seven.GateStar.Bank

theorem r013131212 : AllLabels ⟨0,1,3⟩ ⟨1,3,1⟩ ⟨2,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs131F.fits Hubs212F.fits Hubs013N.sound Hubs131F.sound Hubs212F.sound true 2 Joint.F1721.selected Joint.F1721.complete

end Seven.GateStar.Bank
