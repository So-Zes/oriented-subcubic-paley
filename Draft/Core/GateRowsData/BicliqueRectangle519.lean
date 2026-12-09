module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs151FSound
public import Draft.Core.GateRowsData.Hubs350FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F519

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs350F.chart Hubs151F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x153a68fa731b0d4580f, 0x1a3cd1e6e63298c4e1e, 0xd4653214f19ca61a, 0xca604be441d8c01a,
   0xd326abf519bca21a, 0x188bfd94c62b8f42c0b, 0x1a5bede2d76520c1001, 0x19e48df6e2531945a02,
   0x1a2c8594b74c0f05204, 0x1a54ca210d5dad49402, 0x195369446f2d8f44202, 0xd1e0eca4a9f8ae2c]

def area0 : Nat := 0x323b1ba91d900201891e3c083

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xca9fecb581f46c27, 0xcf226d5562606e29, 0xd1e00e757a54ba14, 0xd2e20e54f234e62d,
   0xc4d8eb7469d8981a, 0xca634a635114441a, 0xd2e42ea5f0f06e1a, 0x17fb2918782c1344204,
   0x19eca604ba388d83401, 0x17ebf19c762c9184e21, 0x1a3b9d4e7e38974700a, 0x19a399ae952c09c2c0f]

def area1 : Nat := 0x25800146482144c0030000d0c

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x18331d7c53250682602, 0x17c3493458228b02c01, 0x1a3b9d4e692e8e8360a]

def area2 : Nat := 0x40000002004000000000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨3,5,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨3,5,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F519

namespace Seven.GateStar.Bank

theorem r001350151 : AllLabels ⟨0,0,1⟩ ⟨3,5,0⟩ ⟨1,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs350F.fits Hubs151F.fits Hubs001N.sound Hubs350F.sound Hubs151F.sound true 1 Joint.F519.selected Joint.F519.complete

end Seven.GateStar.Bank
