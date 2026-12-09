module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs114FSound
public import Draft.Core.GateRowsData.Hubs143FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F399

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs143F.chart Hubs114F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x354a9470e439, 0x355a9475c4ab, 0x17eb8cea06, 0x31d570e40c05,
   0x356a93f4e403, 0x1aa2a8e205, 0x3568e46d563c, 0x30872184aa06,
   0x1aab80e218, 0x31c6e228f23e, 0x3527d291463c, 0x2e4711c87c28]

def area0 : Nat := 0xffffedf7ffffffefffffffffd4d5852f87bfffee7ffffffffffffedf7ffffffabfbffffffd4d5812f87bfbfae7ffdfffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1aa465a803, 0x1aa1c47a06, 0x1aac69c6a9]

def area1 : Nat := 0x20084010001846100500541000004011441200c0000000000265877d282996612450055da40004011441241c7753a6c130

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,4,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,4,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F399

namespace Seven.GateStar.Bank

theorem r001143114 : AllLabels ⟨0,0,1⟩ ⟨1,4,3⟩ ⟨1,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs143F.fits Hubs114F.fits Hubs001N.sound Hubs143F.sound Hubs114F.sound true 0 Joint.F399.selected Joint.F399.complete

end Seven.GateStar.Bank
