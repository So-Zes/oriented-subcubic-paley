module

public import Draft.Core.GateMaskRectangles
public import Draft.Core.GateRowsData.P0FW196
public import Draft.Core.GateRowsData.P0NW2
public import Draft.Core.GateRowsData.P1FW1
public import Draft.Core.GateRowsData.P1FW14
public import Draft.Core.GateRowsData.P3FW1
public import Draft.Core.GateRowsData.P4FW1
public import Draft.Core.GateRowsData.P4NW1

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F888

def V0 : Projection := ⟨P0NW2.weights,P0NW2.weights,P4NW1.weights⟩
theorem fits0 : V0.Matches ⟨0,0,4⟩ true :=
  ⟨P0NW2.correct,P0NW2.correct,P4NW1.correct⟩

def V1 : Projection := ⟨P0FW196.weights,P1FW14.weights,P1FW1.weights⟩
theorem fits1 : V1.Matches ⟨0,1,1⟩ false :=
  ⟨P0FW196.correct,P1FW14.correct,P1FW1.correct⟩

def V2 : Projection := ⟨P1FW14.weights,P4FW1.weights,P3FW1.weights⟩
theorem fits2 : V2.Matches ⟨1,4,3⟩ false :=
  ⟨P1FW14.correct,P4FW1.correct,P3FW1.correct⟩

def table : Masks.Tables := ⟨V0.view,V1.view,V2.view⟩
abbrev Covered := Masks.Claim ⟨2,196,196⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x89a56c3, 0xb244c9b, 0x80e00a3, 0x93c5e9b, 0x8068c9b, 0x9600ac3, 0x8be28a3, 0xa080ac3]

def area0 : Nat := 0xff7fdcf77f9ce67fdfbeefbfcffe7fb90c6ffffdbfff7f14b0000000000000000000000000000000000000000000000000

theorem checked0 : Covered area0 :=
  Masks.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x87a7c9b, 0x84d1451, 0xab62861, 0x835a861, 0xcd85e9b, 0x83e8c9b, 0x85872a3, 0xcd84c9b]

def area1 : Nat := 0x84334952fc36fd3fc29f8fff4ff42fe3ff9afe00000003495d86535d9006641794d319eb7d641900739bc425211ff5f759

theorem checked1 : Covered area1 :=
  Masks.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x81db661, 0xaa11461, 0x9c80051, 0x9ca5c31, 0x80a9a9b, 0xa025c31, 0xb714431, 0xb90e4c3]

def area2 : Nat := 0xfeafd2bf6afd2b9a2bf6b9b28080f4ac400ffaf6c9feafd2bbffbffefffbffebffbffe7ffbffafffb7bebdabbfefffbfbe

theorem checked2 : Covered area2 :=
  Masks.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x80c72a3, 0x81d2231, 0x8122aa3, 0xa711431, 0xb551461, 0x89872a3, 0x9e27231, 0x81d2431]

def area3 : Nat := 0xdb4f6d325816d3ffccb60db4fff32d836d1ffcc000d30d6d1824d7d7310ddd74a7f197ff7cd540413fdfc67ddd6300d611

theorem checked3 : Covered area3 :=
  Masks.packed hubs3 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| area3)) = mask 392 := by decide +kernel
  intro x y z hx hy hz bit
  rw [← covers] at bit
  exact (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := (area0 ||| area1)) (b := (area2 ||| area3)) (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := area0) (b := area1) @checked0 @checked1) (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := area2) (b := area3) @checked2 @checked3)) hx hy hz bit

end Seven.GateStar.Joint.F888

namespace Seven.GateStar.Bank

theorem r004011143 : AllLabels ⟨0,0,4⟩ ⟨0,1,1⟩ ⟨1,4,3⟩ :=
  Masks.direct Joint.F888.fits0 Joint.F888.fits1 Joint.F888.fits2 Joint.F888.complete

end Seven.GateStar.Bank
