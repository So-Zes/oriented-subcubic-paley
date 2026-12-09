module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueWidths
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs302FSound
public import Draft.Core.GateRowsData.Hubs540FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1349

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs302F.chart Hubs540F.chart
abbrev Covered := Masks.Cover ⟨28,49,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1953a4940c, 0x197c1de422, 0x1a03b97010, 0x174a552222,
   0x19941d6a92, 0x17c23c9411, 0x197c91601a, 0x19339d0645,
   0x176a651a22, 0x1749284011, 0x1772c0ee23, 0x183bb96a77]

def area0 : Nat := 0x9ffefef55affefff6bdbfdffe7ffbfbd56affbffdfdebf5ffdffefff7f3ffeff72b5af97bf7ffbffdfeeffbf1c2d6bf567dffefaf4f89f8f3e7cfbc1e7e7dfbf3d44bbe9d79a76fe73f97bed7b3dbbfefff7f7afd7ff5efe6fefbf3faf7fb7f7df9fd7bfdbfbebc7ebdfedfdffefe5eff6fefbb36af7b37f7d70f97bfdbfbeecdcbdf6dfdff6cf5efe6fefef5f2e75b3f7cd91d7bf9bfbefcfabdecdfdf5c3f5e7e6fefbf3f2f3fb5f6f5af

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1822f1600c, 0x195b38b022, 0x14a9fca840, 0x197c81d222,
   0x195358940c, 0x146930440c, 0x197c8dce22, 0x1943a4fe11,
   0x1941dc8a23, 0x1913fcee22, 0x1839eca821, 0x19533cfe5a]

def area1 : Nat := 0x9e6cf9fb60a1cf2234ed9050fffdfbf6febf73c88d3b64143a3ef93b35859fdf7ffffbdafe59f266ef8387ef4f8d3675fbf3a7c69b1a5c803448d1a00086bb7efddac1f3ca8d3b7c1c3967c99bbe0e1cf2234ed9050ceb57e74faf2f6a30f9d7c79ebffdfdfbebcf8d7ae9c965e7c2346400b260c6000d10746949df9d4eacb87428c0a7461c286bd74e4b2f3e35eba725979f32e5eb93ab4eda8c3e75f1e7a77e753ab2e1c75cbd7a7569d

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x17b334f840, 0x17c1e08a0c]

def area2 : Nat := 0xb1064c8b12288100508850200080284428101620c9916245100000000000001005088502000000000000000401422140800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,1⟩ ⟨3,0,2⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,1⟩ ⟨3,0,2⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1349

namespace Seven.GateStar.Bank

theorem r011302540 : AllLabels ⟨0,1,1⟩ ⟨3,0,2⟩ ⟨5,4,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs011N.fits Hubs302F.fits Hubs540F.fits Hubs011N.sound Hubs302F.sound Hubs540F.sound true 2 Joint.F1349.selected Joint.F1349.complete

end Seven.GateStar.Bank
