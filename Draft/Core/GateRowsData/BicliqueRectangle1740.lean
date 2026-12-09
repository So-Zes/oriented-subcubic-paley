module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs134FSound
public import Draft.Core.GateRowsData.Hubs202FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1740

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs134F.chart Hubs202F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x34e6aa6c6018, 0x3368694c6028, 0x3156cb550a30, 0x3477eb557a6e,
   0x336429b8b618, 0x34e8a30cc651, 0x3156daf51453, 0x3468ab710a61,
   0x3508ba7c5204, 0x34b621a8be19, 0x3436ca9d0a28, 0x34e9b4553862]

def area0 : Nat := 0x7ffcff7fb67fff9ef5ff7fdfd261bbee7bff7fcbf77ffe7bffffed71f96efffac7ff77fdfd661abea13deffc9f7fbfef7f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3156a1a85a18, 0x3467fb494630, 0x351a5bf9bc76, 0x3368930d3631,
   0x347869a86230, 0x34751a24bc18, 0x336853550c61]

def area1 : Nat := 0x61cbafb82eb0fe403befec2160fa000101d29a9c668309c7365a59e0247d9bf759c1c8469400006c01b5708d10d44758e5

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨1,3,4⟩ true 0 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨1,3,4⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1740

namespace Seven.GateStar.Bank

theorem r013134202 : AllLabels ⟨0,1,3⟩ ⟨1,3,4⟩ ⟨2,0,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs134F.fits Hubs202F.fits Hubs013N.sound Hubs134F.sound Hubs202F.sound true 0 Joint.F1740.selected Joint.F1740.complete

end Seven.GateStar.Bank
