module

public import Draft.Core.GateMaskRectangles
public import Draft.Core.GateRowsData.P0FW196
public import Draft.Core.GateRowsData.P0NW2
public import Draft.Core.GateRowsData.P3FW1
public import Draft.Core.GateRowsData.P4FW1
public import Draft.Core.GateRowsData.P4FW14
public import Draft.Core.GateRowsData.P4NW1

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F935

def V0 : Projection := ⟨P0NW2.weights,P0NW2.weights,P4NW1.weights⟩
theorem fits0 : V0.Matches ⟨0,0,4⟩ true :=
  ⟨P0NW2.correct,P0NW2.correct,P4NW1.correct⟩

def V1 : Projection := ⟨P0FW196.weights,P4FW14.weights,P4FW1.weights⟩
theorem fits1 : V1.Matches ⟨0,4,4⟩ false :=
  ⟨P0FW196.correct,P4FW14.correct,P4FW1.correct⟩

def V2 : Projection := ⟨P4FW14.weights,P4FW1.weights,P3FW1.weights⟩
theorem fits2 : V2.Matches ⟨4,4,3⟩ false :=
  ⟨P4FW14.correct,P4FW1.correct,P3FW1.correct⟩

def table : Masks.Tables := ⟨V0.view,V1.view,V2.view⟩
abbrev Covered := Masks.Claim ⟨2,196,196⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x8421a55, 0x8b0a272, 0x8b50039, 0x808e239, 0x80478e4, 0x8095472, 0x805fab9, 0x8128c8e]

def area0 : Nat := 0xf7ff7fd639beffdb6b1bda08d6dab2fa6bbc67718fe39bffff6ff3df6319ef78a6b5bd43392d636da29ac6771cde33bf7f

theorem checked0 : Covered area0 :=
  Masks.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x8a8c440, 0x8566631, 0x80d0040, 0x859faeb, 0x8093679, 0x8214647, 0x80d7279, 0x80e829b]

def area1 : Nat := 0xefffaeffbf80003ffa948826aafefbfa8dafffbaefef7b9ef59558c6795c421611bc2700018c6f9cf461611bc27794d0c5

theorem checked1 : Covered area1 :=
  Masks.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x90c06ab, 0x8dcd40e, 0x8e006ab, 0x80d7272, 0x8994647, 0x8361062, 0x84d9e31, 0x84e6631]

def area2 : Nat := 0x6d25001ab681b00003bff8022ada0fc8290ef3f94d2921949f9fff7fbdbd77d09413650000f6b7dd4efd79f7f7fbdffe7f

theorem checked2 : Covered area2 :=
  Masks.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x8ec06ab, 0x85ce239, 0x89078e4, 0x8795472, 0x8855239, 0xadce239, 0x9d078e4, 0x8095272]

def area3 : Nat := 0xfeffbddf7bfff7ffef5adfff9fdfb6df7ffefffddffbbfe77ce7b39d67397f5afeb5ad5ed010816d37ffefff59d6b39214

theorem checked3 : Covered area3 :=
  Masks.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x9c0a207, 0x8b4e039, 0x96006ab, 0x9dc7000]

def area4 : Nat := 0x4c140000da00008b6b36d00002480da0290c9251050801105fc9fd2fbdaec23db6f36df9cee6bbdaf6d3d92fd6db88fd27

theorem checked4 : Covered area4 :=
  Masks.packed hubs4 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) = mask 392 := by decide +kernel
  intro x y z hx hy hz bit
  rw [← covers] at bit
  exact (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := (area0 ||| area1)) (b := (area2 ||| (area3 ||| area4))) (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := area0) (b := area1) @checked0 @checked1) (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := area2) (b := (area3 ||| area4)) @checked2 (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := area3) (b := area4) @checked3 @checked4))) hx hy hz bit

end Seven.GateStar.Joint.F935

namespace Seven.GateStar.Bank

theorem r004044443 : AllLabels ⟨0,0,4⟩ ⟨0,4,4⟩ ⟨4,4,3⟩ :=
  Masks.direct Joint.F935.fits0 Joint.F935.fits1 Joint.F935.fits2 Joint.F935.complete

end Seven.GateStar.Bank
