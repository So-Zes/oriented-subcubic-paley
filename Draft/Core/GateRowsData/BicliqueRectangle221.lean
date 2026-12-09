module

public import Draft.Core.GateMaskRectangles
public import Draft.Core.GateRowsData.P0NW2
public import Draft.Core.GateRowsData.P1FW1
public import Draft.Core.GateRowsData.P1FW14
public import Draft.Core.GateRowsData.P1NW1
public import Draft.Core.GateRowsData.P3FW1
public import Draft.Core.GateRowsData.P4FW1

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F221

def V0 : Projection := ⟨P0NW2.weights,P0NW2.weights,P1NW1.weights⟩
theorem fits0 : V0.Matches ⟨0,0,1⟩ true :=
  ⟨P0NW2.correct,P0NW2.correct,P1NW1.correct⟩

def V1 : Projection := ⟨P1FW14.weights,P1FW1.weights,P3FW1.weights⟩
theorem fits1 : V1.Matches ⟨1,1,3⟩ false :=
  ⟨P1FW14.correct,P1FW1.correct,P3FW1.correct⟩

def V2 : Projection := ⟨P1FW14.weights,P4FW1.weights,P3FW1.weights⟩
theorem fits2 : V2.Matches ⟨1,4,3⟩ false :=
  ⟨P1FW14.correct,P4FW1.correct,P3FW1.correct⟩

def table : Masks.Tables := ⟨V0.view,V1.view,V2.view⟩
abbrev Covered := Masks.Claim ⟨2,196,196⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x9e14631, 0x9959861, 0x9a66c18, 0x8e66c18, 0x8f28818, 0xa29e818, 0xa8ca218, 0x994a230]

def area0 : Nat := 0xfaffe71ffd55b4f9cce70fef7f557fd25b5b0afc31fd9f296baad645ed95c86b82d9a6e71f7456699886ba2cb60f41c000

theorem checked0 : Covered area0 :=
  Masks.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x930d428, 0x8d9a818, 0x9a8a218, 0x8e5a828, 0x944d430, 0x9c19861, 0xa54d430, 0x941a828]

def area1 : Nat := 0x8420108a0851092080b282ca0820eca400024a00000001109f7fffffefebffdbff4b689edabfe7fe3ff53ff22920650000

theorem checked1 : Covered area1 :=
  Masks.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xa54f028, 0xba4ce51, 0xaa4ce51, 0xa611451, 0x8f9a828, 0xa01a818, 0x900d428, 0xa45a828]

def area2 : Nat := 0x5f50000410165000004101650000594059400000005f50000ffff7e6ffad6f77de63ecfb7bbea5fffedf3de0290ffef7ee

theorem checked2 : Covered area2 :=
  Masks.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0xa78b230, 0x8fe8c9b, 0x8c5e018, 0x8d26c18, 0x8c62a30, 0x9353628, 0x8f0f428, 0xb10f028]

def area3 : Nat := 0xbeffffeffddff5fffffffd7dfef6dfd7ffbffff7fe5752be8b02714dc535411e92775dd04714ddd77411f94751d0000000

theorem checked3 : Covered area3 :=
  Masks.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x988b030, 0x9622a30, 0xa54986a, 0xa4c828a, 0x995d451, 0x9893628, 0xa8d1451]

def area4 : Nat := 0x9a6b9cdc4338c7ff73f9fe67b9cdf67bbdf8a6bf8f8021450fffdec725a3ff629019ee77d8a406fb9df46b180000001ff7

theorem checked4 : Covered area4 :=
  Masks.packed hubs4 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) = mask 392 := by decide +kernel
  intro x y z hx hy hz bit
  rw [← covers] at bit
  exact (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := (area0 ||| area1)) (b := (area2 ||| (area3 ||| area4))) (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := area0) (b := area1) @checked0 @checked1) (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := area2) (b := (area3 ||| area4)) @checked2 (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := area3) (b := area4) @checked3 @checked4))) hx hy hz bit

end Seven.GateStar.Joint.F221

namespace Seven.GateStar.Bank

theorem r001113143 : AllLabels ⟨0,0,1⟩ ⟨1,1,3⟩ ⟨1,4,3⟩ :=
  Masks.direct Joint.F221.fits0 Joint.F221.fits1 Joint.F221.fits2 Joint.F221.complete

end Seven.GateStar.Bank
