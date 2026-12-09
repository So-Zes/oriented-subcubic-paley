module

public import Draft.Core.GateMaskRectangles
public import Draft.Core.GateRowsData.P0FW1
public import Draft.Core.GateRowsData.P0NW2
public import Draft.Core.GateRowsData.P1FW49
public import Draft.Core.GateRowsData.P2FW1
public import Draft.Core.GateRowsData.P3FW1
public import Draft.Core.GateRowsData.P4NW1

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1034

def V0 : Projection := ⟨P0NW2.weights,P0NW2.weights,P4NW1.weights⟩
theorem fits0 : V0.Matches ⟨0,0,4⟩ true :=
  ⟨P0NW2.correct,P0NW2.correct,P4NW1.correct⟩

def V1 : Projection := ⟨P2FW1.weights,P3FW1.weights,P0FW1.weights⟩
theorem fits1 : V1.Matches ⟨2,3,0⟩ false :=
  ⟨P2FW1.correct,P3FW1.correct,P0FW1.correct⟩

def V2 : Projection := ⟨P1FW49.weights,P2FW1.weights,P0FW1.weights⟩
theorem fits2 : V2.Matches ⟨1,2,0⟩ false :=
  ⟨P1FW49.correct,P2FW1.correct,P0FW1.correct⟩

def table : Masks.Tables := ⟨V0.view,V1.view,V2.view⟩
abbrev Covered := Masks.Claim ⟨2,49,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x11eae5e447, 0x1059924847, 0x1824f11c55, 0x188ce9ba07, 0x163c589007, 0x1514e91007, 0x13c991e447, 0x100b01d647]

def area0 : Nat := 0x1678dba0058f8806002cc8356

theorem checked0 : Covered area0 :=
  Masks.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1193211c55, 0x100a459e0e, 0x17582d1c55, 0x23a8f21e5a48, 0x119411728e, 0x11acc64847, 0x119505acb9, 0x10203e82eb]

def area1 : Nat := 0x338d1f57cfdfe005e2c024021

theorem checked1 : Covered area1 :=
  Masks.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x100cac1679, 0x10087a4847, 0x11bbaa1007, 0x11e931640e, 0x158c85d679, 0x11a9bd6440, 0x166a425240, 0x101206660e]

def area2 : Nat := 0x85e244a9142cdcf357f57480

theorem checked2 : Covered area2 :=
  Masks.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1013e01ef2, 0x100a643c55, 0x100a22661c, 0x1012459e0e, 0x11ea46661c, 0x11c131640e, 0x1301210007]

def area3 : Nat := 0x1b340519a366df3d0ac480c68

theorem checked3 : Covered area3 :=
  Masks.packed hubs3 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| area3)) = mask 98 := by decide +kernel
  intro x y z hx hy hz bit
  rw [← covers] at bit
  exact (Masks.Claim.join (D := ⟨2,49,686⟩) (T := table) (a := (area0 ||| area1)) (b := (area2 ||| area3)) (Masks.Claim.join (D := ⟨2,49,686⟩) (T := table) (a := area0) (b := area1) @checked0 @checked1) (Masks.Claim.join (D := ⟨2,49,686⟩) (T := table) (a := area2) (b := area3) @checked2 @checked3)) hx hy hz bit

end Seven.GateStar.Joint.F1034

namespace Seven.GateStar.Bank

theorem r004230120 : AllLabels ⟨0,0,4⟩ ⟨2,3,0⟩ ⟨1,2,0⟩ :=
  Masks.direct Joint.F1034.fits0 Joint.F1034.fits1 Joint.F1034.fits2 Joint.F1034.complete

end Seven.GateStar.Bank
