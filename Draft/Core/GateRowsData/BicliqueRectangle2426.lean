module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs413FSound
public import Draft.Core.GateRowsData.Hubs454FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2426

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs413F.chart Hubs454F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x30175a90d64e, 0x690f2751f8d632, 0x3016b300c81c, 0x61ef6641e48423,
   0x34880b591c4e, 0x34f87a90c61c, 0x608d64ea54c816, 0x62cdd64275005c,
   0x69f0f6b1e4540e, 0x602d659238c817, 0x658fa792909c1c, 0x690c8438b4501a]

def area0 : Nat := 0x7fe28020001bac0003ff2ffb4420e263f2d7fdab637da7bee5c4218c0a0bf5bbcabfebbc22bbaea6e80af7fee2bfde7ffe

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x5f4ce642d8d64e, 0x610eb6ea74c85c, 0x67b2c91c049c2a, 0x348843750e5c,
   0x658d6601ac2a0e, 0x690f2521f8d646, 0x602d6471244813, 0x6670780bbd4887,
   0xd2202b7521142e0d, 0x34887b198007, 0x3016eac90e5c, 0x6671678375705c]

def area1 : Nat := 0xfe540000003693f017509fe78484d86fd0fd05fb0bde746911212bb1ce109a41691fb47f96db460139243b52f31be94fb4

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6910f671542a0c, 0x657255f9e49c23, 0x69f0c52198b031, 0x6910f62b04f062,
   0x666eb522389c08, 0x674eb5f8c83e12, 0xd222d0d67990481d]

def area2 : Nat := 0x288a0001a4022088040000082693080002308003428ac800000008a09485a414000004a105880a8034218010990d487

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,1,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,1,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2426

namespace Seven.GateStar.Bank

theorem r034413454 : AllLabels ⟨0,3,4⟩ ⟨4,1,3⟩ ⟨4,5,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs413F.fits Hubs454F.fits Hubs034N.sound Hubs413F.sound Hubs454F.sound true 0 Joint.F2426.selected Joint.F2426.complete

end Seven.GateStar.Bank
