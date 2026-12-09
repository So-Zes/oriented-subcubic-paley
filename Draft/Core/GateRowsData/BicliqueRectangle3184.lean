module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs003FSound
public import Draft.Core.GateRowsData.Hubs144NSound
public import Draft.Core.GateRowsData.Hubs211FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3184

def table : Masks.Tables := Masks.Tables.stored Hubs144N.chart Hubs003F.chart Hubs211F.chart
abbrev Covered := Masks.Cover ⟨392,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd468edb58a650c5f, 0x6710c69268ce53, 0x61cc7502147e1a, 0x68f1a6ca30be29,
   0x5f2d55f9d0dc53, 0xc51d4cb5f99c5202, 0x6a50b6aa70dc35, 0x6891c6da9cd25f,
   0xb1d7e863e9606e1a, 0xce5f6e5712d50c35, 0xce624e35f8f8280a, 0x636d9562712235]

def area0 : Nat := 0x19c452e0e7cd4f375c4cb322e5fb323cd19373c73f2c3c7bf16161bb06545fe973c09a149a59f47bf1ff520c4bf17ff5ef

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 392) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x68f036dac50c5f, 0x616d54e1b86e1f, 0xcca28db4c18c783b, 0xd2e38ff6cb355c2f,
   0x65b046da9d0c5f, 0x69adf5318cb62f, 0x688d55f99c7c1b, 0x69b00639d4a62f,
   0xd2e28d2541683402, 0xd360cc7632d4ea60, 0x6730b58a146e2d, 0x6691263b04dc4d]

def area1 : Nat := 0xa61a98f15b6398043492d040242a0436bdb24fcd8d9986fbf83ea29150f4001000255b005b405d04505312e63ff11da63f

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 392) hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x673126c9b86e27, 0x616e3511b86e26, 0x69b1463298d24f, 0x69b0b6aafcdc53,
   0xcadaaa24e218be38, 0xc4a00e06da64dc5f]

def area2 : Nat := 0x3ae800000000000000000000420a000000000008012aa889b0490418804e142105400003fc419812c5d7059c09f825e569

theorem checked2 : Covered area2 :=
  Masks.Cover.product (Masks.Product.column 392) hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,4,4⟩ ⟨0,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨1,4,4⟩ ⟨0,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3184

namespace Seven.GateStar.Bank

theorem r144003211 : AllLabels ⟨1,4,4⟩ ⟨0,0,3⟩ ⟨2,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs144N.fits Hubs003F.fits Hubs211F.fits Hubs144N.sound Hubs003F.sound Hubs211F.sound false 2 Joint.F3184.selected Joint.F3184.complete

end Seven.GateStar.Bank
