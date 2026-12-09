module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs144FSound
public import Draft.Core.GateRowsData.Hubs240FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F491

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs240F.chart Hubs144F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1ab3711420, 0x1a33f5d8a3, 0x33a953fd8883, 0x2dc3a990c232,
   0x3483d1c45018, 0x3466e228f261, 0x3467a28d1472, 0x34a6e9b8c259,
   0x34d9cb710e6a, 0x3196ca28c861, 0x3559d3fd8875, 0x346359886228]

def area0 : Nat := 0x69c05240243ffe0213ffefdf8b6808687b0bff0090befeef6248151d8433f7f000338dd4b40000d32186fffc000f3bafef208400086cbdff120bdbfd29c00019000987b68000fbeb4536da552994abf6b0003769fca587004800902fd00843fd0d74010220a06c0bf80242bbebbf8000e6bc1042aec0008e377bf0002b4e861bbee000208eafb8000a08e1b227e4482065fca700022d00263af90002ef9d14d10974a4100ecb40008da4328

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x33a7519ca232, 0x34886b50ce32, 0x350a4370d663, 0x2d463b0c5004,
   0x316639a8c84c, 0x1a33f54649, 0x3017a3886018, 0x3468e8e44418,
   0x30e61ac8dc64, 0x3367eb8990ab, 0x31c80b546004, 0x31d80311469d]

def area1 : Nat := 0x4a1006000002f043d12f762d009208002b8882a2baabcec2b0a3800082180008a7929fc274ace00100820a7028eab3f88e0319062800a262f38ace3f9bec730000000c18e2dbc8f703d210126400800203988a41719b6fd1000000dbcd0fc5f736f7aadc4320ae220abafcca698ce2df145229fc4362de7b7f3dd2bb8554423addf2fb8aeed37eef30003213f49bce377bf71f495c400485f4428b7d650ccff24994a4021fda42693d83440

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x3066ea351461, 0x2d6359384617, 0x3486e28d1424, 0x356a2459fa62,
   0x33a7eb919e1a, 0x34f7ea8ce651, 0x3567228c5011, 0x34b6e1286422,
   0x3287eb58600a, 0x3529d190a228, 0x3016eb510030, 0x3367ea750415]

def area2 : Nat := 0x53018450040791df6594600986ba6bb8a6c00087282000000410c0116dd6139dff00020c3020304ae13c000e7382020084060c10d02740545b6000004814c16d16119c577ff965101a0168c83029c6103bfe494196c1de04f075f01e457d0dfc679a3ee00025bf82eb1cf16c196c9450084b7ee19656f608f00023a8069332cc3791de07318c709845a41cfe1b216da0c30002535000255594545fe924c9490d9408482e006147909ce

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x34e6e3214618, 0x33673b71145b, 0x3469928cd41a, 0x2c86326d1461,
   0x34e99b5590be, 0x348749a8c818, 0x1a33f54692, 0x1971c8a228,
   0x3474ea54c445, 0x2fd722905001, 0x3464a1ac4218, 0x33480b18600a]

def area3 : Nat := 0x1850024514513001118d677d0828bdff6f230ad41770bddfb2092b7ad9e8000105325f70ce04cb5aa6ba252f07c635ad6a308642c9ae8922000ba7e5104040ade947204a0450c36d6d32920d61d8241091186240f5a441410844b09bd81549f5d4d4000289a12c24ba04cabaa3248004a27e4b88024455b77dc57813299f020a08e81729d7201800034de082929cc22b4ddc5701028db00026d21147bff734c04809800928028140074c000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x2a8522289c35, 0x316871ccc830, 0x3489fbf586a3, 0x3156e190c661,
   0x2d4642752237, 0x3486eb010e6f, 0x34757274c43e, 0x2d6359386000,
   0x32b75a8cf44e, 0x3467c3d0d647, 0x2fd6b2651c59, 0x31c61aa4c85c]

def area4 : Nat := 0x4dd54254d75661000000019c46039cee21a506400000022231d26259c9642080000000cd7504ac96e253441800000032570963523849524900000005df6858cdee21249040000003973cd2d4698404368000000001a1274008400000000044191a7460398090241052024039e6b7d10f40200af000000040010130009009423800400013ae623c007008c01b000900009390e7200d850605c01202510977addc61718501901200104141871

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x691206aa78500c, 0x68cff51a6ce038]

def area5 : Nat := 0x900000000000000000000000000000000000000000000000000000000000000000000000020800000000000000000000000000000000000000000000012980000000000020800000000000000084000000000000000000000000000000000000000000000008413540000000000000000002184ba00000000000000000000000000000000000000000000000cc0000000000000000000000000000

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5)))

theorem complete : Covered exteriorArea :=
  ((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨2,4,0⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨2,4,0⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F491

namespace Seven.GateStar.Bank

theorem r001240144 : AllLabels ⟨0,0,1⟩ ⟨2,4,0⟩ ⟨1,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs240F.fits Hubs144F.fits Hubs001N.sound Hubs240F.sound Hubs144F.sound true 0 Joint.F491.selected Joint.F491.complete

end Seven.GateStar.Bank
