module

public import Draft.Core.GateMaskRectangles
public import Draft.Core.GateRowsData.P0FW1
public import Draft.Core.GateRowsData.P0FW14
public import Draft.Core.GateRowsData.P0NW28
public import Draft.Core.GateRowsData.P1FW1
public import Draft.Core.GateRowsData.P1FW14
public import Draft.Core.GateRowsData.P1NW14
public import Draft.Core.GateRowsData.P3FW1
public import Draft.Core.GateRowsData.P4FW1

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1399

def V0 : Projection := ⟨P0NW28.weights,P1NW14.weights,P1FW1.weights⟩
theorem fits0 : V0.Matches ⟨0,1,1⟩ true :=
  ⟨P0NW28.correct,P1NW14.correct,P1FW1.correct⟩

def V1 : Projection := ⟨P4FW1.weights,P0FW1.weights,P3FW1.weights⟩
theorem fits1 : V1.Matches ⟨4,0,3⟩ false :=
  ⟨P4FW1.correct,P0FW1.correct,P3FW1.correct⟩

def V2 : Projection := ⟨P1FW14.weights,P0FW14.weights,P4FW1.weights⟩
theorem fits2 : V2.Matches ⟨1,0,4⟩ false :=
  ⟨P1FW14.correct,P0FW14.correct,P4FW1.correct⟩

def table : Masks.Tables := ⟨V0.view,V1.view,V2.view⟩
abbrev Covered := Masks.Claim ⟨28,14,196⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xba89875, 0x84e363e, 0x84caaaa, 0x87d623e, 0x82d5438, 0x82eaa38, 0x83eaa38, 0x8315438]

def area0 : Nat := 0x530bef3f18fed30003c23f9cfc6300032130003e63f18fed3c00fe73f18fef3e94fc23f18fe730003e73c00dc61f18fedf

theorem checked0 : Covered area0 :=
  Masks.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x829c438, 0xa68e203, 0x9e41c3c, 0x9d15438, 0xaa52238, 0x9d55438, 0x87aaa38, 0x99d5438]

def area1 : Nat := 0xf4ffcffc21fdfff4ff5eff7ffcffd7375efb0ef1adf3fc000d3870a64219086f3ffcfff3fd086f3fd4c7f3fe0a0f3fc000

theorem checked1 : Covered area1 :=
  Masks.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x844e03c, 0x8fe3806, 0xa547803, 0x9c6a403, 0x87d5c75, 0xab41c3c, 0x83e3670, 0xab81c3c]

def area2 : Nat := 0xfdb6a29edb7f2dfdf776dfdf7b6dfdb7d6db8e6529b8e7b2d00024296493d2db8a6f29bca6429bca6529a8a6f29ecb5924

theorem checked2 : Covered area2 :=
  Masks.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x9f6a403, 0x9c15205, 0x834ea3c, 0xaa63670, 0xaa4ea3c, 0x8795c70, 0xab92238, 0x839c43e]

def area3 : Nat := 0xdd756544953bfff7ffffec5b48b2cdf316dfffedbacd74410cdf7dbfa6ea128efff37deffe9ba84a337dcdf7dbfcd74000

theorem checked3 : Covered area3 :=
  Masks.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0xb88e203, 0x8a9543c, 0x9daaa38]

def area4 : Nat := 0xcd5fb57cd5f357cd5fb57ed5f357cd5d145884d840e94d1456102213884c000e94e213e94e213884d840e94c000e94c000

theorem checked4 : Covered area4 :=
  Masks.packed hubs4 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) = mask 392 := by decide +kernel
  intro x y z hx hy hz bit
  rw [← covers] at bit
  exact (Masks.Claim.join (D := ⟨28,14,196⟩) (T := table) (a := (area0 ||| area1)) (b := (area2 ||| (area3 ||| area4))) (Masks.Claim.join (D := ⟨28,14,196⟩) (T := table) (a := area0) (b := area1) @checked0 @checked1) (Masks.Claim.join (D := ⟨28,14,196⟩) (T := table) (a := area2) (b := (area3 ||| area4)) @checked2 (Masks.Claim.join (D := ⟨28,14,196⟩) (T := table) (a := area3) (b := area4) @checked3 @checked4))) hx hy hz bit

end Seven.GateStar.Joint.F1399

namespace Seven.GateStar.Bank

theorem r011403104 : AllLabels ⟨0,1,1⟩ ⟨4,0,3⟩ ⟨1,0,4⟩ :=
  Masks.direct Joint.F1399.fits0 Joint.F1399.fits1 Joint.F1399.fits2 Joint.F1399.complete

end Seven.GateStar.Bank
