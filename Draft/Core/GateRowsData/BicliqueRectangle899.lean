module

public import Draft.Core.GateMaskRectangles
public import Draft.Core.GateRowsData.P0FW1
public import Draft.Core.GateRowsData.P0FW196
public import Draft.Core.GateRowsData.P0NW2
public import Draft.Core.GateRowsData.P1FW1
public import Draft.Core.GateRowsData.P1FW14
public import Draft.Core.GateRowsData.P4FW14
public import Draft.Core.GateRowsData.P4NW1

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F899

def V0 : Projection := ⟨P0NW2.weights,P0NW2.weights,P4NW1.weights⟩
theorem fits0 : V0.Matches ⟨0,0,4⟩ true :=
  ⟨P0NW2.correct,P0NW2.correct,P4NW1.correct⟩

def V1 : Projection := ⟨P0FW196.weights,P1FW14.weights,P1FW1.weights⟩
theorem fits1 : V1.Matches ⟨0,1,1⟩ false :=
  ⟨P0FW196.correct,P1FW14.correct,P1FW1.correct⟩

def V2 : Projection := ⟨P4FW14.weights,P1FW1.weights,P0FW1.weights⟩
theorem fits2 : V2.Matches ⟨4,1,0⟩ false :=
  ⟨P4FW14.correct,P1FW1.correct,P0FW1.correct⟩

def table : Masks.Tables := ⟨V0.view,V1.view,V2.view⟩
abbrev Covered := Masks.Claim ⟨2,196,196⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xc755a20, 0x8d17608, 0x8ed5610, 0x93a6c08, 0x9324a08, 0xb0c0841, 0x8e40282, 0xb953641]

def area0 : Nat := 0xf7ff5fdffff5ffbfdffffffffffffffe597affb5fdf39f4f50000000000000000000000000000000000000000000000000

theorem checked0 : Covered area0 :=
  Masks.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x9555610, 0x8ee4a20, 0xac52449, 0xa712449, 0x8ea2a10, 0xacc7292, 0x9a9c849, 0x80514b3]

def area1 : Nat := 0xdbdf6ffb09ec270b28000db676dbb09c0000b2ac27d2476f7acf4000b4945a59c26fbf96dc401b6961938c26db71446b3d

theorem checked1 : Covered area1 :=
  Masks.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x87c7292, 0x82d2449, 0x88ce493, 0x8a872f5, 0x80072b3, 0xb855641, 0x82a3a82, 0x8153641]

def area2 : Nat := 0x2fc01842fe00002fc3bfc6ff0bf82fe0bd82f513c42fc0000bfffdf5fff3ffebfebffefffef68fff3ffebfebdf79eea087

theorem checked2 : Covered area2 :=
  Masks.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0xb4d14b3, 0x93a4a08, 0x8352692, 0x87dea49, 0x98e2a10, 0x8ca6c08, 0x84dc849, 0xaac7292]

def area3 : Nat := 0x94b777d000153d4b235bdcfe0248d6f75b9dfb752ddb2452cfe7f3953fd8e63ff5739ffefce40308b39f8433fbf36dffdd

theorem checked3 : Covered area3 :=
  Masks.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0xab47292, 0x80114b3, 0x8095692, 0x8e67c20, 0x84e4cec, 0xb507292, 0x8564cec, 0x9ad7610]

def area4 : Nat := 0xf9e7e79f187e79d9640000003e79f187659d9640000003e79ce7f3df7b58e42ff7f39beb7ded60003bdfce67ad7fb5f31d

theorem checked4 : Covered area4 :=
  Masks.packed hubs4 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) = mask 392 := by decide +kernel
  intro x y z hx hy hz bit
  rw [← covers] at bit
  exact (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := (area0 ||| area1)) (b := (area2 ||| (area3 ||| area4))) (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := area0) (b := area1) @checked0 @checked1) (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := area2) (b := (area3 ||| area4)) @checked2 (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := area3) (b := area4) @checked3 @checked4))) hx hy hz bit

end Seven.GateStar.Joint.F899

namespace Seven.GateStar.Bank

theorem r004011410 : AllLabels ⟨0,0,4⟩ ⟨0,1,1⟩ ⟨4,1,0⟩ :=
  Masks.direct Joint.F899.fits0 Joint.F899.fits1 Joint.F899.fits2 Joint.F899.complete

end Seven.GateStar.Bank
