module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs035NSound
public import Draft.Core.GateRowsData.Hubs350FSound
public import Draft.Core.GateRowsData.Hubs444FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2608

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs350F.chart Hubs444F.chart
abbrev Covered := Masks.Cover ⟨7,49,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x16a308d451, 0x33661228de51, 0x3368a97ca028, 0x30d609a8c027,
   0x33e6b9b4d451, 0x34664a8cd060, 0x34c8ab71ae6a, 0x336813258451,
   0x34e8ac41462e, 0x61ab12f8a03608, 0x3154da18de18, 0x34686b4cc024]

def area0 : Nat := 0x4f020d5eb567e78106ae42b0f31780572051f9e041abd6a0fcf5e015c8541c62f06ad1aa0e31783560059f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x186b29468a, 0x1a6350d451, 0x3376c30cd451, 0x34e8637ca22c,
   0x3104da28c219, 0x3466e1842e0c, 0x2fd4f194c228, 0x3466a328ba28,
   0x34aa3c153661, 0x29b3d1845c28, 0x69d046d8c04c20, 0x6712e919a86c18]

def area1 : Nat := 0x11e48091006c08f3414fd1260409f024689b0624901234c1811e482860a6c1861414707320c0120244103

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1a7400c210, 0x2dc51a284822, 0x30e7a28d326a, 0x3137eaeca218,
   0x2c9619bca216, 0x346869844208, 0x2dc519b8601d, 0x662c3430bc3010,
   0x67ce833998a230]

def area2 : Nat := 0x12467480a00780803a4098034480000008004261848022002014234019000090200000000801299202801a

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,5⟩ ⟨3,5,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,3,5⟩ ⟨3,5,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2608

namespace Seven.GateStar.Bank

theorem r035350444 : AllLabels ⟨0,3,5⟩ ⟨3,5,0⟩ ⟨4,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs035N.fits Hubs350F.fits Hubs444F.fits Hubs035N.sound Hubs350F.sound Hubs444F.sound true 1 Joint.F2608.selected Joint.F2608.complete

end Seven.GateStar.Bank
