module

public import Draft.Core.GateMaskRectangles
public import Draft.Core.GateRowsData.P0FW1
public import Draft.Core.GateRowsData.P0NW2
public import Draft.Core.GateRowsData.P1FW1
public import Draft.Core.GateRowsData.P1FW14
public import Draft.Core.GateRowsData.P1FW49
public import Draft.Core.GateRowsData.P4NW1
public import Draft.Core.GateRowsData.P5FW1

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F969

def V0 : Projection := ⟨P0NW2.weights,P0NW2.weights,P4NW1.weights⟩
theorem fits0 : V0.Matches ⟨0,0,4⟩ true :=
  ⟨P0NW2.correct,P0NW2.correct,P4NW1.correct⟩

def V1 : Projection := ⟨P1FW14.weights,P1FW1.weights,P0FW1.weights⟩
theorem fits1 : V1.Matches ⟨1,1,0⟩ false :=
  ⟨P1FW14.correct,P1FW1.correct,P0FW1.correct⟩

def V2 : Projection := ⟨P1FW49.weights,P5FW1.weights,P0FW1.weights⟩
theorem fits2 : V2.Matches ⟨1,5,0⟩ false :=
  ⟨P1FW49.correct,P5FW1.correct,P0FW1.correct⟩

def table : Masks.Tables := ⟨V0.view,V1.view,V2.view⟩
abbrev Covered := Masks.Claim ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xa01ba40, 0x11c3756407, 0x120b20d647, 0x10453e4847, 0xb3cb880, 0xa1dba40, 0x137b756407, 0x10a9c96407]

def area0 : Nat := 0x6d0594a496d95b6d6d258656db0a482905b6d650500001b0bce2f7bbffed2dbffafffbda6fffbffe521affa4219484bbe

theorem checked0 : Covered area0 :=
  Masks.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x102301c847, 0x10f1924855, 0x9ca1e55, 0xb918079, 0x104321728e, 0x1043224855, 0x1020b17247, 0x100b5a1e55]

def area1 : Nat := 0xffffffff47fffffeffff7fffffbfdef795fe73fdfedcf7fe70000000000000000000000000000000000000000000000000

theorem checked1 : Covered area1 :=
  Masks.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1079924847, 0x132301c847, 0x102239c847, 0x1002015607, 0x133971000e, 0x10ab915607, 0x105b217279, 0x1382415607]

def area2 : Nat := 0x16907e4ab1aff6b69add69fdafe6bf5a922a6980000d005a416d35a7d69d5a756d95a7d6d75a7569f5b7420b5a5d6d4000

theorem checked2 : Covered area2 :=
  Masks.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x124ba2ac0e, 0x11baac8007, 0x10143de4b9, 0x1043ca3a79, 0x107d58d647, 0x11bba16407, 0x133922660e, 0x149ba2ac0e]

def area3 : Nat := 0x9ec44911046fb1b6c4d21bec449124829b0a6c46101a44000024209a8269000c3670d9c22e090c265040c10709bc228000

theorem checked3 : Covered area3 :=
  Masks.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x11b972660e, 0x11ca1e101c, 0x100bae828e, 0x1359924855, 0xaad0e40, 0x10ab92660e, 0x1119c96407, 0x167a1d5607]

def area4 : Nat := 0x843891ec07890ec43b81e843b10c404b90cec78000484890cdd77edbff7ffddff7ffdfdd27fd7ff7ff49d927249dd74ad2

theorem checked4 : Covered area4 :=
  Masks.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x120376ac0e, 0x1101924847, 0x11ca1e10b2, 0x100b0282eb, 0x100c758079, 0x118a74b880, 0x131459ba40, 0x11cb217279]

def area5 : Nat := 0x5dd9ff6f95bff6ffdbc52ff5bff6794bfb6b098c127419754bfcffb7bf6df6dbfcefff3da6fa3eef9f6dabca2120003fe7

theorem checked5 : Covered area5 :=
  Masks.packed hubs5 (by decide +kernel)

def hubs6 : List Nat :=
  [0x149a42101c, 0x1030e6101c]

def area6 : Nat := 0x4101840610000071800007181c600001c6041018402000000

theorem checked6 : Covered area6 :=
  Masks.packed hubs6 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| (area1 ||| area2)) ||| ((area3 ||| area4) ||| (area5 ||| area6))) = mask 392 := by decide +kernel
  intro x y z hx hy hz bit
  rw [← covers] at bit
  exact (Masks.Claim.join (D := ⟨2,196,686⟩) (T := table) (a := (area0 ||| (area1 ||| area2))) (b := ((area3 ||| area4) ||| (area5 ||| area6))) (Masks.Claim.join (D := ⟨2,196,686⟩) (T := table) (a := area0) (b := (area1 ||| area2)) @checked0 (Masks.Claim.join (D := ⟨2,196,686⟩) (T := table) (a := area1) (b := area2) @checked1 @checked2)) (Masks.Claim.join (D := ⟨2,196,686⟩) (T := table) (a := (area3 ||| area4)) (b := (area5 ||| area6)) (Masks.Claim.join (D := ⟨2,196,686⟩) (T := table) (a := area3) (b := area4) @checked3 @checked4) (Masks.Claim.join (D := ⟨2,196,686⟩) (T := table) (a := area5) (b := area6) @checked5 @checked6))) hx hy hz bit

end Seven.GateStar.Joint.F969

namespace Seven.GateStar.Bank

theorem r004110150 : AllLabels ⟨0,0,4⟩ ⟨1,1,0⟩ ⟨1,5,0⟩ :=
  Masks.direct Joint.F969.fits0 Joint.F969.fits1 Joint.F969.fits2 Joint.F969.complete

end Seven.GateStar.Bank
