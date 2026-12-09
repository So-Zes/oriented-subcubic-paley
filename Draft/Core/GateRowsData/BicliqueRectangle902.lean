module

public import Draft.Core.GateMaskRectangles
public import Draft.Core.GateRowsData.P0FW196
public import Draft.Core.GateRowsData.P0NW2
public import Draft.Core.GateRowsData.P1FW1
public import Draft.Core.GateRowsData.P1FW14
public import Draft.Core.GateRowsData.P3FW1
public import Draft.Core.GateRowsData.P4FW14
public import Draft.Core.GateRowsData.P4NW1

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F902

def V0 : Projection := ⟨P0NW2.weights,P0NW2.weights,P4NW1.weights⟩
theorem fits0 : V0.Matches ⟨0,0,4⟩ true :=
  ⟨P0NW2.correct,P0NW2.correct,P4NW1.correct⟩

def V1 : Projection := ⟨P0FW196.weights,P1FW14.weights,P1FW1.weights⟩
theorem fits1 : V1.Matches ⟨0,1,1⟩ false :=
  ⟨P0FW196.correct,P1FW14.correct,P1FW1.correct⟩

def V2 : Projection := ⟨P4FW14.weights,P1FW1.weights,P3FW1.weights⟩
theorem fits2 : V2.Matches ⟨4,1,3⟩ false :=
  ⟨P4FW14.correct,P1FW1.correct,P3FW1.correct⟩

def table : Masks.Tables := ⟨V0.view,V1.view,V2.view⟩
abbrev Covered := Masks.Claim ⟨2,196,196⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x805e447, 0x9ae9e47, 0x811d679, 0x8091c55, 0xb20b079, 0xb8464b9, 0x8ee9e8e, 0x9a1ac55]

def area0 : Nat := 0xfff7ffb3ef3fffff9fffbfbffdf7d6b7defffffffbd6f4bb80000000000000000000000000000000000000000000000000

theorem checked0 : Covered area0 :=
  Masks.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x8ede479, 0x9918047, 0x8b56440, 0x8a66680, 0x80d4040, 0x86e9e8e, 0x80e4647, 0x84d0cb2]

def area1 : Nat := 0xbffe29a3dc3ff3b2af7ffdfec000dbcfffb0003fffbfeefbaed95f39feec650beff7bda887fbbbac6a21f6f5f39ed95651

theorem checked1 : Covered area1 :=
  Masks.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x885e447, 0x8090eb2, 0x9c8b807, 0x8149c79, 0x8ed80eb, 0x9427407, 0x8e22c0e, 0x8c62c0e]

def area2 : Nat := 0x23135a9b7bdffe7fd76d9f7f79c9fb741a40003cbb27309e4fffbffe0843fff9a5fffefffa79ebffbb68ffd8000ff7fffe

theorem checked2 : Covered area2 :=
  Masks.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0xa00b807, 0x8c52207, 0x8c67207, 0x819ac55, 0x9e0b807, 0x8dd2207, 0xaa8ce07, 0x819d679]

def area3 : Nat := 0xb287fafd6b538a2aab38ddabffaf0001baabaa768bd2940005759df60001ffc0003ffcfff80007ff3ffe77dbffe0000df4

theorem checked3 : Covered area3 :=
  Masks.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x8e5ba1c, 0x885ac55, 0x99dd40e, 0xb90f255]

def area4 : Nat := 0x6313fedc63400000036c9d2375ad000000000036c9c217fedeb31ffeffb3edc5940000fde9ffeeb316500002f68f94bacc

theorem checked4 : Covered area4 :=
  Masks.packed hubs4 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) = mask 392 := by decide +kernel
  intro x y z hx hy hz bit
  rw [← covers] at bit
  exact (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := (area0 ||| area1)) (b := (area2 ||| (area3 ||| area4))) (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := area0) (b := area1) @checked0 @checked1) (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := area2) (b := (area3 ||| area4)) @checked2 (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := area3) (b := area4) @checked3 @checked4))) hx hy hz bit

end Seven.GateStar.Joint.F902

namespace Seven.GateStar.Bank

theorem r004011413 : AllLabels ⟨0,0,4⟩ ⟨0,1,1⟩ ⟨4,1,3⟩ :=
  Masks.direct Joint.F902.fits0 Joint.F902.fits1 Joint.F902.fits2 Joint.F902.complete

end Seven.GateStar.Bank
