module

public import Draft.Core.GateMaskRectangles
public import Draft.Core.GateRowsData.P0FW1
public import Draft.Core.GateRowsData.P0NW2
public import Draft.Core.GateRowsData.P1FW1
public import Draft.Core.GateRowsData.P1FW14
public import Draft.Core.GateRowsData.P4FW1
public import Draft.Core.GateRowsData.P4NW1

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F963

def V0 : Projection := ⟨P0NW2.weights,P0NW2.weights,P4NW1.weights⟩
theorem fits0 : V0.Matches ⟨0,0,4⟩ true :=
  ⟨P0NW2.correct,P0NW2.correct,P4NW1.correct⟩

def V1 : Projection := ⟨P1FW14.weights,P1FW1.weights,P0FW1.weights⟩
theorem fits1 : V1.Matches ⟨1,1,0⟩ false :=
  ⟨P1FW14.correct,P1FW1.correct,P0FW1.correct⟩

def V2 : Projection := ⟨P1FW14.weights,P4FW1.weights,P0FW1.weights⟩
theorem fits2 : V2.Matches ⟨1,4,0⟩ false :=
  ⟨P1FW14.correct,P4FW1.correct,P0FW1.correct⟩

def table : Masks.Tables := ⟨V0.view,V1.view,V2.view⟩
abbrev Covered := Masks.Claim ⟨2,196,196⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xa50e45c, 0x8e56415, 0x9ae9e32, 0x86dd64e, 0xb75645c, 0xa750e5c, 0x9be7415, 0x8869e32]

def area0 : Nat := 0xff79f5ebe3ddd6b63f34c771cc03ef399c6ff7df4f0000fdcffffdb7fefff67ffffffffdbfdbffffff6fed86f63ed87397

theorem checked0 : Covered area0 :=
  Masks.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x8211c32, 0x9c8044e, 0x82a1e64, 0x8518064, 0xaae9e32, 0xa1e7415, 0xb90086b, 0xb598032]

def area1 : Nat := 0xfffbffefffbffefffbffefffbffefffbffefffbffefffbffedd44c93924d6d1af497d18d400005b46bd2ff4c000dd44000

theorem checked1 : Covered area1 :=
  Masks.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xa1dc815, 0x8de7415, 0x89d566b, 0x891564e, 0x9013a23, 0xaca7415, 0xb94b815, 0xb3d645c]

def area2 : Nat := 0x6711fd6ed1f9c7e7179c7ff5ffd7e71f9c700039c77b54000fffedbfbffdfedffddffdfdbedaffff6b6affdfffffd9c308

theorem checked2 : Covered area2 :=
  Masks.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x901c89d, 0x8e62c2a, 0x9c93a23, 0x94ce8c0, 0x9253a87, 0x8b9566b, 0x8e61023, 0x902662a]

def area3 : Nat := 0xbaecfb9aca4c20bee6e29bac6fb9aca6eb10000000bac4f29ffe7ffdfff7ffdfff7ffd7ff7ffdfff7ffdfbe7ffdff67ff9

theorem checked3 : Covered area3 :=
  Masks.packed hubs3 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| area3)) = mask 392 := by decide +kernel
  intro x y z hx hy hz bit
  rw [← covers] at bit
  exact (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := (area0 ||| area1)) (b := (area2 ||| area3)) (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := area0) (b := area1) @checked0 @checked1) (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := area2) (b := area3) @checked2 @checked3)) hx hy hz bit

end Seven.GateStar.Joint.F963

namespace Seven.GateStar.Bank

theorem r004110140 : AllLabels ⟨0,0,4⟩ ⟨1,1,0⟩ ⟨1,4,0⟩ :=
  Masks.direct Joint.F963.fits0 Joint.F963.fits1 Joint.F963.fits2 Joint.F963.complete

end Seven.GateStar.Bank
