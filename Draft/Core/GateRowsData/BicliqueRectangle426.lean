module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs141FSound
public import Draft.Core.GateRowsData.Hubs153FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F426

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs153F.chart Hubs141F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x31652274e43c, 0x301673216430, 0x18b290c855, 0x3566420c7601,
   0x2fd6e28c5414, 0x3484ea0cc828, 0x32080b518618, 0x2c8521146428,
   0x3489fc34d428, 0x33a3d1c8640c, 0x61aae4aa28f861, 0x348519146a23]

def area0 : Nat := 0x7b9b27d89ef2ba7468c1a5478a9b3e36f853fab74ffd2bfce76bc60d47683d354b39a3e34b5ff1ae8c62fe69d1e306c51f862e77f077c06bc4037cad5aa8ef50151800168e8db66ad9f526cd3db800fbe44030000d7bfe6ebf7ef9daeb7eb306857e2a3ee89bf446ead59f64a5fa9daf183579adf4d569c38f8fad7bf7b8ffc779adbb4c5b15fe18b9da018a01af12fdbbdfebf7bd405d60345adab4c1a143758d3af7f805ef9123c0083de

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x32c8a3217c30, 0x2ee691acc218, 0x33a934598c9b, 0x34f74b74e42d,
   0x3564e98c5c23, 0x33a8b405c439, 0x3486ca289232, 0x31b8b3a5806a,
   0x3476d3595623, 0x3489d3913a71, 0x33a572906428, 0x19d4593a04]

def area1 : Nat := 0xefae6fff0f3f5b766fc8312eee0d1b0053a3b366dd8f6445f771078756ed7e317ac87a766cd8dbe0309bfa0079d000000d9834680b468f80c1ac6e300035a41a43fbe3f6d1724001df8f90206dc0f7e5bfe03f8011f88eb89fe19cef6cd90f67e4f9a05868a855ffc1ae1278f217c02382bd7874d08163240fd93000e0821523400000149d00660040a000532e03040180000000020900014bda17c910257e285283ba77cd942f00fe7407f

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x3489d21c6413, 0x5fad5518ec600d, 0x2e5559908a04, 0x3154da30c861,
   0x3566428d1429, 0x3467ea282a0a, 0x34e5c290a230, 0x34f74b754632,
   0x33a8ab10c639, 0x3549d4758c15, 0x346439e8641a, 0x316558d45417]

def area2 : Nat := 0xec8b9c66bcda1a74a1d3f7a8b81a110d1310162f80bc7a4006b3a04effc5a9bf703fd3a201f804009de86e467008dfda80b60c0000144035be00d7e90dff9b85fda5168000b801e7c804e014804785bd27402f1a0001f08ddf863ed0e1d1ac00265abe6adc0116fd5ef1b3f80dba0b8814b88bb106cd8db226ddf386047f0b6ed913468000226af83affc47bd018000fe16cd1fe0007fbaf80003022880a76c000ed9807f00380000001f00

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x3486b2285424, 0x35683aa0d63b, 0x31a6eab47222, 0x353561c8b80c,
   0x33a8b2749436, 0x18b3592c2a, 0x34880bc87832, 0x346519844621,
   0x2fd643011a87, 0x30f7b354c839, 0x2d567a74e45c, 0x3367e3210432]

def area3 : Nat := 0x6d82c362dce81076a9dda568838310f402300127189d0274608ec54147c003403233b2af1c06191ee07bbe011805200500000004e011e300142a980a35da0000819e10000580bf6afd7000002b01bc734bdeaf5e0089abd5050b0019dcdfe256803af8706940201ee2d3f9940012152c6ecd1802fcbf1264c805a5ba7680920342f3cfdd9900fc0581800000be036c100000682450920660006b540085b01a0000000000001d7ffeed78008

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x316539e88c31, 0x3477a2751862, 0x33a7fb9d8859, 0x3448c4554e3d]

def area4 : Nat := 0x20061140044880040028348008000a76e0000040050860000009c00406b805305caa002342c220030000000000000017000000000b80004100000000000000e4000000040000ba0005000840000000011071da9b6a44000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,5,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,5,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F426

namespace Seven.GateStar.Bank

theorem r001153141 : AllLabels ⟨0,0,1⟩ ⟨1,5,3⟩ ⟨1,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs153F.fits Hubs141F.fits Hubs001N.sound Hubs153F.sound Hubs141F.sound true 1 Joint.F426.selected Joint.F426.complete

end Seven.GateStar.Bank
