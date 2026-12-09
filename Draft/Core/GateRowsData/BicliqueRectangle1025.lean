module

public import Draft.Core.GateMaskRectangles
public import Draft.Core.GateRowsData.P0NW2
public import Draft.Core.GateRowsData.P1FW14
public import Draft.Core.GateRowsData.P3FW1
public import Draft.Core.GateRowsData.P3FW196
public import Draft.Core.GateRowsData.P4FW1
public import Draft.Core.GateRowsData.P4FW14
public import Draft.Core.GateRowsData.P4NW1

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1025

def V0 : Projection := ⟨P0NW2.weights,P0NW2.weights,P4NW1.weights⟩
theorem fits0 : V0.Matches ⟨0,0,4⟩ true :=
  ⟨P0NW2.correct,P0NW2.correct,P4NW1.correct⟩

def V1 : Projection := ⟨P1FW14.weights,P4FW1.weights,P3FW1.weights⟩
theorem fits1 : V1.Matches ⟨1,4,3⟩ false :=
  ⟨P1FW14.correct,P4FW1.correct,P3FW1.correct⟩

def V2 : Projection := ⟨P3FW196.weights,P4FW14.weights,P4FW1.weights⟩
theorem fits2 : V2.Matches ⟨3,4,4⟩ false :=
  ⟨P3FW196.correct,P4FW14.correct,P4FW1.correct⟩

def table : Masks.Tables := ⟨V0.view,V1.view,V2.view⟩
abbrev Covered := Masks.Claim ⟨2,196,196⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x9a176ab, 0x8044072, 0x8802039, 0x81410e4, 0x80c2039, 0x8184072, 0x82d5600, 0x84c7200]

def area0 : Nat := 0xf2ff4dfdfffcf3dfff7ebffff7fbdfffdffd3f7cfffdfe823e1cf00e90a725cb0cf25cf9fe42bc973e7ff1cfe7fa8a4000

theorem checked0 : Covered area0 :=
  Masks.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x8149239, 0x858e400, 0x80d2472, 0x8788000, 0x8f50472, 0x9808239, 0x82cec00, 0x9304072]

def area1 : Nat := 0x57c54f2c025cf6d49fcfff7ff42be33fdff57d5cff0001472fdfbd6ee53f962edffd7be5ffd7fe5af96efdffd7ee4fc000

theorem checked1 : Covered area1 :=
  Masks.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x8f126ab, 0x8204072, 0x810f239, 0x80c8239, 0x9449272, 0x858ec00, 0x8787200, 0x8108239]

def area2 : Nat := 0xfbdded6a22d4c3fbff4d3f3fee9bc30fce7fbffc7fd2f4000eff71ffd6bf6dbf7df7dffbff5bfdf7fefff7ff67d611bbff

theorem checked2 : Covered area2 :=
  Masks.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x8050472, 0x8109239, 0x81d2472, 0x84c9239, 0x82ce400, 0x9310472, 0x8d0f239, 0x84002ab]

def area3 : Nat := 0xdfc77bfc4b6db7f4bf9cff7ff52fe73fdfffff692ad4b43b2bbeeafaaa6d8d6baefadff3feebbeb7fcfffbfeafa92e4000

theorem checked3 : Covered area3 :=
  Masks.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x87808ab, 0x8f16472, 0x93ce639, 0x80904ab]

def area4 : Nat := 0xc6f611c441735dd47735d5dc711d4d5777dd2f4250449600c92f209e00052d3904f2dfdbe6013cb6f6fbd2f425000824be

theorem checked4 : Covered area4 :=
  Masks.packed hubs4 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) = mask 392 := by decide +kernel
  intro x y z hx hy hz bit
  rw [← covers] at bit
  exact (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := (area0 ||| area1)) (b := (area2 ||| (area3 ||| area4))) (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := area0) (b := area1) @checked0 @checked1) (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := area2) (b := (area3 ||| area4)) @checked2 (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := area3) (b := area4) @checked3 @checked4))) hx hy hz bit

end Seven.GateStar.Joint.F1025

namespace Seven.GateStar.Bank

theorem r004143344 : AllLabels ⟨0,0,4⟩ ⟨1,4,3⟩ ⟨3,4,4⟩ :=
  Masks.direct Joint.F1025.fits0 Joint.F1025.fits1 Joint.F1025.fits2 Joint.F1025.complete

end Seven.GateStar.Bank
