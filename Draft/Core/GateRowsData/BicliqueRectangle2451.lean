module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs434FSound
public import Draft.Core.GateRowsData.Hubs452FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2451

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs434F.chart Hubs452F.chart
abbrev Covered := Masks.Cover ⟨2,196,33614⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd1a16d44d9b06c30, 0x1a34da1a9f46a286e24, 0x1853d18ea3361446228, 0x3176d319469b4517c6419,
   0xcd9fad85f994a228, 0x1a3c2dfcd4428d46028, 0x19c449bcc74e228c251, 0x19bc35fce96b30cce51]

def area0 : Nat := 0x10c0000000000067c0070698593023808c028c0870424000010c43b0000000040010706b8592063808c068818f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1a745d8ea34d984942e, 0x19bc55fae96e30cce17, 0x1a3361acbf350dc3218, 0x1a6b714683350dc5c25,
   0x1a34d218cc63a69145f, 0x1a7445b2c1519a8be37, 0x1a33f5bcbf5f1945017, 0x30b7f3519c962f94c6428]

def area1 : Nat := 0x10d1000000000640ad00000d000140100044086000000102090d10000000026c0ad91284d1001601902640879328001

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xcda00d463a28c216, 0x1a342da8ce339844819, 0x1a745216a3368d46016, 0x1a3371a4a74d2446626,
   0x34d903f5a8831b8a43416, 0x19b4353e8b308c45e20, 0x185b1d466c359445025, 0x1a74098eb35113c5818]

def area2 : Nat := 0x802400002a048b0208000000001012a808a027800002480098024108058008200000000000148068810000201080648001

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1a24c9d6a74d99cc216, 0x1a5d1a16d4609fcce07, 0x19b45d8ec64f184a028, 0x1a6d122b12519a86e1a,
   0x18ab5d8ebf45140600d, 0x3449bc3590c63699cc227, 0x3329545db4a32f8c85020, 0xcda1ac961a18c24d]

def area3 : Nat := 0x600420100010414440000000000000010004205b410404000000000000000000020020004000908c00100000000004000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x1a33618695349745018, 0x19b42d848b288c4600c, 0x1a745d88c34d97c8219, 0x1a7455ecdb50a7cd230,
   0x19c449b89c451a8bc37, 0x185b514a933117c5022, 0x1a6c317ca33510c6e1c, 0x1a24ade8dc511b4c228]

def area4 : Nat := 0x8200000000000000035c00000000100000005000c080104000710e8000114040100014510080410100040510a0006

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x1a74d9fadb522086a30, 0x19ec55a4c34619c4c11, 0x1a343a16a3458d86024, 0x1a736186a1371a4a217,
   0x1a342da8bf51274ce30, 0x1a6cda1ad0618c45e20, 0x1a742da8c34e994a241, 0x1a7455f8d462178401b]

def area5 : Nat := 0x2800000000082000000800b008002480000228002000040402801200480105000000104b018000000000228501

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

def hubs6 : List Nat :=
  [0x1a33f5b8a34518c8437, 0x19b4558e9e451843009, 0x189c2da8c34ca28be24, 0x19bc55bcc75fa28c20d,
   0x1a6c51b6c3338602609, 0x1984ae04f463a8ca228, 0x1a33f586b73393c5017, 0x185b513c6c339845024]

def area6 : Nat := 0x12080000000000040010000001000000000102000004001020000000000000000000000218000000000000000040008000

theorem checked6 : Covered area6 :=
  Masks.Cover.packed hubs6 (by decide +kernel)

def hubs7 : List Nat :=
  [0x1a2401b4a3451a8ce61, 0x34d974814683369a86e29, 0x32e89bb186783385c2c12, 0x3368a2f1146d1b0c04018,
   0x33f63afd145e208ac3e08, 0x33374b1d7e8a3d1446013]

def area7 : Nat := 0x210c165000000004a012c84100600010000049000000000000000000000000000000000000000000000000000000000

theorem checked7 : Covered area7 :=
  Masks.Cover.packed hubs7 (by decide +kernel)

def exteriorArea : Nat := (((area0 ||| area1) ||| (area2 ||| area3)) ||| ((area4 ||| area5) ||| (area6 ||| area7)))

theorem complete : Covered exteriorArea :=
  (((checked0.join checked1).join (checked2.join checked3)).join ((checked4.join checked5).join (checked6.join checked7)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,3,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,3,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F2451

namespace Seven.GateStar.Bank

theorem r034434452 : AllLabels ⟨0,3,4⟩ ⟨4,3,4⟩ ⟨4,5,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs434F.fits Hubs452F.fits Hubs034N.sound Hubs434F.sound Hubs452F.sound true 2 Joint.F2451.selected Joint.F2451.complete

end Seven.GateStar.Bank
