module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs121FSound
public import Draft.Core.GateRowsData.Hubs401FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1859

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs401F.chart Hubs121F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd12049b489c04e0f, 0x656df65a40fa1f, 0x65b035dae8981f, 0xbedd4924095c9013,
   0x66291279303c0f, 0xc95c6da5ba981a0b, 0xbedd8e868a443c0b, 0x65b2590ba95e13,
   0xbcd94a23f1d0b04c, 0xcfa4702449d43e1e, 0xba13290220d0401e, 0xd15f6f84f9f47e2c]

def area0 : Nat := 0xde6ec03a62bd0f000230b2c22d8af62eb0f3e7ef1b962ac9b0004b085c24209be1df9b000078e626ff8f765ff9b1e24392

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xc0de6bb5d1303c16, 0x698e0489201a01, 0x6a73d57a247c13, 0xd1256f87532cb018,
   0xd2608df4813c1a0b, 0xd1646a6459b4983b, 0xca52490409303c0f, 0xcade0a24ca44fc28,
   0x5f2ea489f8903e, 0x606ba489303e0d, 0x65b21751303e13, 0xcc5e6b12c9203c0f]

def area1 : Nat := 0x1fb93087dd2a608e90f008d30ca49c38628af2211849807e3bd0bf00ffb28d20000300e42d844bb6a15a8fdb7d6dcb3

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xcf2430a5796c260d, 0xd1a46b7489a4b04c, 0xcae531765a98ae16, 0x6689948920501f,
   0x606f15b9f4f44f, 0x678ea57a44260d, 0x622e84c130580f, 0x6532876234980f,
   0xba93049241101e0b, 0xc09d0c4532310243, 0xcb64315599e0ae38, 0xca21cd15f2048833]

def area2 : Nat := 0xe3176931840000fb64000021771999638c97b706d2670508630805949ef000000004009ee040452c300c1290e207ed029c

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨4,0,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨4,0,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1859

namespace Seven.GateStar.Bank

theorem r013401121 : AllLabels ⟨0,1,3⟩ ⟨4,0,1⟩ ⟨1,2,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs401F.fits Hubs121F.fits Hubs013N.sound Hubs401F.sound Hubs121F.sound true 2 Joint.F1859.selected Joint.F1859.complete

end Seven.GateStar.Bank
