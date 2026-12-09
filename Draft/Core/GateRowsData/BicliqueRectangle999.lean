module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs131FSound
public import Draft.Core.GateRowsData.Hubs220FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F999

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs131F.chart Hubs220F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x30071a80ea74, 0x35599b4cd44d, 0x3399b450aa3e, 0x354632b55275,
   0x3006da884606, 0x3006da8c4006, 0x3528e1b80803, 0x3448cc598e37,
   0x2d2592b8da51, 0x332712188e2f, 0x354a0c354488, 0x34d8a1c4c81b]

def area0 : Nat := 0xf6dd54517a375bb987f597fa4500cd27001fbc5e11ffbffe5b65d6512983fcf4c63f2d7fa45006e98000fe75e216f3bfff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x31c892b91869, 0x1711c47c03, 0x2e2390f84e06, 0x34e802e55460,
   0x3398a36cb838, 0x352a7c6cd603, 0x3448a2184606, 0x34492465bec3,
   0x3528dc009a46, 0x3549ca18fe03, 0x60ce2480f80c03, 0x30079288fe05]

def area1 : Nat := 0xa00f39d6915df284269b6b11d005a6457d1842b9097d37fdbcee00000b06770ab43ff686d8000a647ef0ef6a7109fc4368

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x34466a88aa03, 0x2eb5a9c4be1b, 0x2c7401c4c25f, 0x35585b95c406,
   0x33e8a1d4aa3e]

def area2 : Nat := 0x60551057da741520a2d3804c2d291474000a430f70484610500010002080001b084ba00002c212e8000024800000000000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨1,3,1⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨1,3,1⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F999

namespace Seven.GateStar.Bank

theorem r004131220 : AllLabels ⟨0,0,4⟩ ⟨1,3,1⟩ ⟨2,2,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs131F.fits Hubs220F.fits Hubs004N.sound Hubs131F.sound Hubs220F.sound true 0 Joint.F999.selected Joint.F999.complete

end Seven.GateStar.Bank
