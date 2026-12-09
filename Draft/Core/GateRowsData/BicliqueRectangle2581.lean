module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs035NSound
public import Draft.Core.GateRowsData.Hubs124FSound
public import Draft.Core.GateRowsData.Hubs343FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2581

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs343F.chart Hubs124F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x689234c9e0420a, 0x690d65a9e0be0a, 0xd3deea23c144360a, 0xd062cfd782184214,
   0x65700782dc280a, 0x69af86a2fcfe1b, 0x69d154a2388014, 0x69af25a9e0980a,
   0x608cd4397c6022, 0xd121ef04b9a85e14, 0xc9e00d4601604c21, 0xc119a642f8bc441b]

def area0 : Nat := 0x18421481040cf7c0004f2bffe

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xbe5e6b83f90c580a, 0x67f205c144240a, 0x69b0b783596e14, 0x5bab14310c500c,
   0x688f95111c4e0a, 0x664d65c1fca21b, 0xcd9f2782a874360a, 0xd3e7b24642dd000a,
   0xce590b83517c580a, 0xcce46d45b9904212]

def area1 : Nat := 0x8a1a2800003280024b0d4801

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,5⟩ ⟨3,4,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,3,5⟩ ⟨3,4,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2581

namespace Seven.GateStar.Bank

theorem r035343124 : AllLabels ⟨0,3,5⟩ ⟨3,4,3⟩ ⟨1,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs035N.fits Hubs343F.fits Hubs124F.fits Hubs035N.sound Hubs343F.sound Hubs124F.sound false 2 Joint.F2581.selected Joint.F2581.complete

end Seven.GateStar.Bank
