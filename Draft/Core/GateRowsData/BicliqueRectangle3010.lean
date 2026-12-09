module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs114FSound
public import Draft.Core.GateRowsData.Hubs133NSound
public import Draft.Core.GateRowsData.Hubs344FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3010

def table : Masks.Tables := Masks.Tables.stored Hubs133N.chart Hubs344F.chart Hubs114F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x355559c80600, 0x352722ad5239, 0x3463c8e44205, 0x3418e3e4e431,
   0x1aa4615272, 0x2e33a9c87c04, 0x3367d2ac863c, 0x3566a1544206,
   0x3558dc69567e, 0x3418ec70c43c, 0x352943117239, 0x3547d28c7839]

def area0 : Nat := 0x97ae5fb842cdfe976ed9f8426dff966cdde972e99f96ae5fbdefe59ff7ff8dbf77e53f926fddff7fffdb96fe79fd6ff69f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x2f27228c7205, 0x2fd6a2249828, 0x355a8c755c3f, 0x356a93897231,
   0x31d8e3915272, 0x32c8eb899a9b, 0x3488e3894072]

def area1 : Nat := 0x24b532964b50000c29329cc2192de4b5b0a6c203086cbd77cc0000001db632c9cb757c409062d9df376d9db577dc5b5

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,3,3⟩ ⟨3,4,4⟩ true 2 &&& exteriorArea = Palette.area ⟨1,3,3⟩ ⟨3,4,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F3010

namespace Seven.GateStar.Bank

theorem r133344114 : AllLabels ⟨1,3,3⟩ ⟨3,4,4⟩ ⟨1,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs133N.fits Hubs344F.fits Hubs114F.fits Hubs133N.sound Hubs344F.sound Hubs114F.sound true 2 Joint.F3010.selected Joint.F3010.complete

end Seven.GateStar.Bank
