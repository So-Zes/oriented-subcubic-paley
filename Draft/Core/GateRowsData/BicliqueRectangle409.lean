module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs143FSound
public import Draft.Core.GateRowsData.Hubs232FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F409

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs143F.chart Hubs232F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x658fa731545c01, 0x33a842c8f239, 0x334963c12c58, 0x3338b3c96472,
   0x2fa75aac8e0e, 0x6a4cf591546006, 0x68296400b42602, 0x333843913a55,
   0x65924713517271, 0x32c7533d1a13, 0x32b471608e11, 0x2fa521e4480c]

def area0 : Nat := 0x96b449886365cb965ec93d4a610d05371eb1476dd9929459fb7b459856367cfb6ac4d3d82c00059af1cb308e49bb7bc5df

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x30867ac90039, 0x646d53c9648002, 0x610f241990aa11, 0x666f471a388e07,
   0x3086d2c91c3e, 0x32c7c3c8380f, 0x2fa59274aa1c, 0x316759dcca0e,
   0x348792582e11, 0x666fa791404804, 0x3338438d1247, 0x2fa74930801f]

def area1 : Nat := 0x435919b563d48302093d785a658702184015f5f25b453c09247db1fb5474086001870d061659f00000001d553754004096

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x2c14b200aa0c, 0x32c78a58aa2e, 0x34875b192c69, 0x33367ac8e440,
   0x333843910040, 0x333802c8aa1c, 0x300591e4aa0e, 0x33d791bcaa36,
   0x35665a588e05, 0x33384224a007, 0x68b233c9002605]

def area2 : Nat := 0x12d00984216cda403a6999a2e00010460ca100229a000040057d0492641dfeec01e45332840007f3c42657f46510000096

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,4,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,4,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F409

namespace Seven.GateStar.Bank

theorem r001143232 : AllLabels ⟨0,0,1⟩ ⟨1,4,3⟩ ⟨2,3,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs143F.fits Hubs232F.fits Hubs001N.sound Hubs143F.sound Hubs232F.sound true 1 Joint.F409.selected Joint.F409.complete

end Seven.GateStar.Bank
