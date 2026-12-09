module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs151FSound
public import Draft.Core.GateRowsData.Hubs434FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2442

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs434F.chart Hubs151F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x602f2520c82a07, 0xd1dbac84e9005816, 0xd2e1f0160a68641c, 0x659016b1fcf255,
   0xc599ea4471945210, 0x68ec85b1acc20e, 0xcea2a9d4a21c8e33, 0x667085921c3208,
   0xd21b0c5471005819, 0xd266f1786300f20e, 0x690f24b1acaa43, 0x675014393c8e20]

def area0 : Nat := 0x6190c6020049082281a8020d0c202a249b06a01820208491802d187900c485100110d5218504900c400c42c585c22b50d

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xd2202eb63a54922d, 0x695367fbc8ce1c, 0x68cfa6b2dcf225, 0x5f2f4521ac8e28,
   0x66efd791b8aa1c, 0x667087cac89217, 0x690dd4fa00b825, 0x5f4f2529e4aa08,
   0xd1a1eee74a585e0e, 0xd21ac8a230c83207, 0xcce12dd59238b241, 0x666d663a386418]

def area1 : Nat := 0x2540004200000404000052844814a0190022800002781099204000000240b04024800002043122210a10a0000800e483

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x67afd792589c19, 0x65923519acaa2b, 0x5ac96459649c07, 0x674f967a7d0e5c,
   0x658f2691e4dc55, 0xd3e2f0a793053e1c, 0xce9fc94470803408, 0xd3df4d6601181807,
   0xd0254eb63a910030, 0xcea02b7401448e29, 0xd21d69d471982c12, 0xcc9acb8592005619]

def area2 : Nat := 0x18110880000000003125015400880900000480021c0c700204015200400db4400000056c10488001820000a04b8401

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0xc21ba87411783e0d, 0x5f4f266a90f24e, 0x6590f80b58641c, 0x69efa6b300fe07,
   0x69f0f66a589c0e, 0x65101759e89c30, 0x5e4a4371382207, 0x6910a6b1acbc0e,
   0x62ccf4ca1c8e10, 0x690f9522388e1a, 0x69123521905007, 0x5f4db521909807]

def area3 : Nat := 0x124000000041290000000000000000000040000084000802986460080024713187002e8241040008a5908430004100a401

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x666dd4ea1c8013, 0xc599ea7439904e16, 0xcea0280238d85a08, 0xd2202cf5191c4e1d,
   0xca22ceb528b42008, 0xc05e4bb53a5c641c, 0xce59eb5432008e29, 0xcca28db67a38801a,
   0xc05b88c32138560e, 0xd35f4a4309748c07, 0xce59eb54391c6410, 0xb3d648e1b0a42e0d]

def area4 : Nat := 0x600088208089210804b0000000030804b092e24bd36800b59904000041000008080000002048001000001000040002604

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0xc41e496371387e31, 0xd31f4d665b10f253, 0xc55d6a44391c1208, 0xd21ba9b4711c2410,
   0xcda02eb47170401d]

def area5 : Nat := 0x10004000000400000000010000000000000000000000ca0000000000000000000000000

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5)))

theorem complete : Covered exteriorArea :=
  ((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,3,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,3,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F2442

namespace Seven.GateStar.Bank

theorem r034434151 : AllLabels ⟨0,3,4⟩ ⟨4,3,4⟩ ⟨1,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs434F.fits Hubs151F.fits Hubs034N.sound Hubs434F.sound Hubs151F.sound true 2 Joint.F2442.selected Joint.F2442.complete

end Seven.GateStar.Bank
