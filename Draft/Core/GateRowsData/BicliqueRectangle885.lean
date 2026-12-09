module

public import Draft.Core.GateMaskRectangles
public import Draft.Core.GateRowsData.P0FW1
public import Draft.Core.GateRowsData.P0FW196
public import Draft.Core.GateRowsData.P0NW2
public import Draft.Core.GateRowsData.P1FW1
public import Draft.Core.GateRowsData.P1FW14
public import Draft.Core.GateRowsData.P4FW1
public import Draft.Core.GateRowsData.P4NW1

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F885

def V0 : Projection := ⟨P0NW2.weights,P0NW2.weights,P4NW1.weights⟩
theorem fits0 : V0.Matches ⟨0,0,4⟩ true :=
  ⟨P0NW2.correct,P0NW2.correct,P4NW1.correct⟩

def V1 : Projection := ⟨P0FW196.weights,P1FW14.weights,P1FW1.weights⟩
theorem fits1 : V1.Matches ⟨0,1,1⟩ false :=
  ⟨P0FW196.correct,P1FW14.correct,P1FW1.correct⟩

def V2 : Projection := ⟨P1FW14.weights,P4FW1.weights,P0FW1.weights⟩
theorem fits2 : V2.Matches ⟨1,4,0⟩ false :=
  ⟨P1FW14.correct,P4FW1.correct,P0FW1.correct⟩

def table : Masks.Tables := ⟨V0.view,V1.view,V2.view⟩
abbrev Covered := Masks.Claim ⟨2,196,196⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x89d8032, 0x9ae9e32, 0x8ee1e64, 0x9c8044e, 0x9d18032, 0xb90086b, 0x8869e32, 0x805645c]

def area0 : Nat := 0xfffbdfffffffffffffffbffffffffffffffffffffffff400016d000016d05b404925b5000000016d000016d0000d6d4000

theorem checked0 : Covered area0 :=
  Masks.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xa750e5c, 0x841d664, 0x89d566b, 0x9cdd64e, 0x891564e, 0x809645c, 0x8b5c89d, 0x8066687]

def area1 : Nat := 0x37dbfffffdd7fe5ffbdf7dffffff00012ca0003df7dffcff6ffcfff9feeeff3b6deffdff9f199bbcfb61ffdfffddb47e73

theorem checked1 : Covered area1 :=
  Masks.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x8e56415, 0x8de7415, 0x8e67415, 0x8edc815, 0x8f67415, 0x902662a, 0x8e61023, 0x86dd64e]

def area2 : Nat := 0x2088baa4bac0a20000c6362880000000000318dbaa4aa8effbffefb7bffedefbffefefbffefffbfbefff2da6ca7bffe

theorem checked2 : Covered area2 :=
  Masks.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x89ce8c0, 0x8b9566b, 0x93e7415, 0x8e63ac0, 0x8e62c2a]

def area3 : Nat := 0xffdfef3ffdffd7ffdfed3dfdc000f38f7d7ff5fed32183ff7fd71dd4eb7bb7cfffbfdeff723baef780007b51dd42823f7c

theorem checked3 : Covered area3 :=
  Masks.packed hubs3 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| area3)) = mask 392 := by decide +kernel
  intro x y z hx hy hz bit
  rw [← covers] at bit
  exact (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := (area0 ||| area1)) (b := (area2 ||| area3)) (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := area0) (b := area1) @checked0 @checked1) (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := area2) (b := area3) @checked2 @checked3)) hx hy hz bit

end Seven.GateStar.Joint.F885

namespace Seven.GateStar.Bank

theorem r004011140 : AllLabels ⟨0,0,4⟩ ⟨0,1,1⟩ ⟨1,4,0⟩ :=
  Masks.direct Joint.F885.fits0 Joint.F885.fits1 Joint.F885.fits2 Joint.F885.complete

end Seven.GateStar.Bank
