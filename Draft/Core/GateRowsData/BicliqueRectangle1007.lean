module

public import Draft.Core.GateMaskRectangles
public import Draft.Core.GateRowsData.P0NW2
public import Draft.Core.GateRowsData.P1FW14
public import Draft.Core.GateRowsData.P3FW1
public import Draft.Core.GateRowsData.P3FW14
public import Draft.Core.GateRowsData.P4FW1
public import Draft.Core.GateRowsData.P4FW14
public import Draft.Core.GateRowsData.P4NW1

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1007

def V0 : Projection := ⟨P0NW2.weights,P0NW2.weights,P4NW1.weights⟩
theorem fits0 : V0.Matches ⟨0,0,4⟩ true :=
  ⟨P0NW2.correct,P0NW2.correct,P4NW1.correct⟩

def V1 : Projection := ⟨P1FW14.weights,P3FW14.weights,P4FW1.weights⟩
theorem fits1 : V1.Matches ⟨1,3,4⟩ false :=
  ⟨P1FW14.correct,P3FW14.correct,P4FW1.correct⟩

def V2 : Projection := ⟨P4FW14.weights,P4FW1.weights,P3FW1.weights⟩
theorem fits2 : V2.Matches ⟨4,4,3⟩ false :=
  ⟨P4FW14.correct,P4FW1.correct,P3FW1.correct⟩

def table : Masks.Tables := ⟨V0.view,V1.view,V2.view⟩
abbrev Covered := Masks.Claim ⟨2,196,196⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x9a862ab, 0x898e239, 0x8195239, 0x808e439, 0x8095472, 0x85ce439, 0x8c9e4ab, 0x80586e4]

def area0 : Nat := 0xd6ffbdfff7ddc7fef7adfdbfffbfef7fdeff3f76dbdefc001f7d7317ecb7fdfdeffaffd39f31feffffff12d0292d6f7a73

theorem checked0 : Covered area0 :=
  Masks.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x8094639, 0x8095272, 0x8994639, 0x8194639, 0x86d7272, 0xb68e239, 0x8bdc839, 0xa88d400]

def area1 : Nat := 0xeffbbfeefafde7bfeffeff7febfbffffdff3b8fecf44a4000e10b80ea02badefbca08ae37b80f8a6beff0000000e118000

theorem checked1 : Covered area1 :=
  Masks.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xa847200, 0x854e039, 0x8a8a272, 0xa74ea00, 0xa887000, 0x8b4e239, 0x811c472, 0xaac7000]

def area2 : Nat := 0x56d0000020945016d00000000090410000016d000056d0000dff7ffeffffdd7fffffdffdfffffff7fffff7ffe7f5ef0000

theorem checked2 : Covered area2 :=
  Masks.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0xa847c00, 0x8d55272, 0xa54e239, 0x805c4ab, 0x8ec06ab, 0x8ec0cab, 0x9c07200, 0x8d55472]

def area3 : Nat := 0x7ed77beeebffdedeffbde2d637bfef7ffdf0002bda2083dfeffd77befeb5fdedefffdfed777bfff7ff5dd947bde20815b4

theorem checked3 : Covered area3 :=
  Masks.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0xaa4e239, 0x8b4e439, 0x9cc0cab, 0x8055639]

def area4 : Nat := 0xe906a9aa8a7ad6ea6c8c2ab8aa9b631faf70002afa4906a9ae926adaaaafaf6eaef8cfeb9eabbe33faf721a2afa4906a9a

theorem checked4 : Covered area4 :=
  Masks.packed hubs4 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) = mask 392 := by decide +kernel
  intro x y z hx hy hz bit
  rw [← covers] at bit
  exact (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := (area0 ||| area1)) (b := (area2 ||| (area3 ||| area4))) (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := area0) (b := area1) @checked0 @checked1) (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := area2) (b := (area3 ||| area4)) @checked2 (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := area3) (b := area4) @checked3 @checked4))) hx hy hz bit

end Seven.GateStar.Joint.F1007

namespace Seven.GateStar.Bank

theorem r004134443 : AllLabels ⟨0,0,4⟩ ⟨1,3,4⟩ ⟨4,4,3⟩ :=
  Masks.direct Joint.F1007.fits0 Joint.F1007.fits1 Joint.F1007.fits2 Joint.F1007.complete

end Seven.GateStar.Bank
