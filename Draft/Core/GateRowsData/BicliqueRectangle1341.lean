module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueWidths
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs150FSound
public import Draft.Core.GateRowsData.Hubs302FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1341

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs302F.chart Hubs150F.chart
abbrev Covered := Masks.Cover ⟨28,49,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xbc8f255, 0xd211c0e, 0x17d3ac380e, 0x1a0ccde4b2,
   0x18b3b0f210, 0x1923acb21c, 0x167a00aa40, 0x17d3590459,
   0x199c921055, 0x19d2381c07, 0x19d458aa1d, 0x184238ac1c]

def area0 : Nat := 0x5ffe5fffebf7efff2ffff4fbf7fe177bf0f5fbffcbfffd7efdffe5defc3972fffaffff5fbf7ff97fffafdf3e7cb9d1838f55eb5ba76af5eb772cdba14ad7ffd7fffafdf3e78b9f1838fdffe5defc3d7ebd3a558953a6fd7fefffffff7efffdfbffefbf7fffffffffdfbffd7af7fbefdffeffffffefffff7efdfefbf7fffffffffdfbf7ffdfcffd7fbdefdfabd76efdf3ffefdfbf7effffffffd7bffe7effe3ffffff7ffefff7efff5ebdfef

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1a42585213, 0x19d3c93a12, 0xc05d62a, 0x1953e94879,
   0x180bc90440, 0x1a7be99e11, 0x199c91860e]

def area1 : Nat := 0x468418108383e1c7141cf9e071e18e0678f0e8d1c7071e387040e3838f1c380000000418010a3880e3cf03021c5073e7804284001000008000100070a00000000020c01870c5033468146843810e3c3a3471c1c78e1c71c3430000180000000106000000000083000e38686000030000000020c0038e1a181060c00000000830000000000418000000000000000000000000001c70d0c083060e3868604183071c343020c18000000000000

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,1⟩ ⟨3,0,2⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,1⟩ ⟨3,0,2⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1341

namespace Seven.GateStar.Bank

theorem r011302150 : AllLabels ⟨0,1,1⟩ ⟨3,0,2⟩ ⟨1,5,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs011N.fits Hubs302F.fits Hubs150F.fits Hubs011N.sound Hubs302F.sound Hubs150F.sound true 2 Joint.F1341.selected Joint.F1341.complete

end Seven.GateStar.Bank
