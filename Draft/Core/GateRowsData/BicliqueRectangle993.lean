module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs131FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F993

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs131F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1ab43d906b, 0x18b3750e5c, 0x1a7c3d9ac0, 0x2ab460e43e1c,
   0x356739c81a07, 0x3478a358d632, 0x1a9c74e816, 0x1ab3915602,
   0x1ab4755839, 0x18db855c2f, 0x1a8c755672, 0x1a7c3d806d]

def area0 : Nat := 0xe9bffddb6cdff7da5dfcfff7c0002081e97ff2f315fffffdffaff59d37a7ff59f69ffcfffcfc836d15b5ef69004fbff7dd

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x33a63a1c6a2a, 0x1ab474e839, 0x1a7aacc84e, 0x1a92887c04,
   0x1ab469c8ab, 0x1aa3814c06, 0x1721c87c01, 0x1ab448e43b]

def area1 : Nat := 0xecff211a08e63b4806bb90ee0000bae77b9ecf4000800be33ecff001a68a60b9a8ab2b1a60000aeaa208fefc000840bc23

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨1,3,1⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨1,3,1⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F993

namespace Seven.GateStar.Bank

theorem r004131111 : AllLabels ⟨0,0,4⟩ ⟨1,3,1⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs131F.fits Hubs111F.fits Hubs004N.sound Hubs131F.sound Hubs111F.sound true 0 Joint.F993.selected Joint.F993.complete

end Seven.GateStar.Bank
