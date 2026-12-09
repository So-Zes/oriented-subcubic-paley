module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs143FSound
public import Draft.Core.GateRowsData.Hubs151FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F405

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs143F.chart Hubs151F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x659017d2c8aa2e, 0xc21e496418902008, 0x6a5338ec2dbab2, 0x658ce401547a08,
   0xd1e0eeb3f1d4c20e, 0x69b33871c8b81f, 0xbfdc6cb582288e1c, 0xccd887e2c11c5e24,
   0xc4dd4be26128521a, 0xd1154964511c8a0e, 0x6ad448b3ac1c03, 0x666f659154300e]

def area0 : Nat := 0x1ed230a865c5cb1a5c78f948e6bb851e5031efe50b14d400012407aa12047ab908c4ab1684421100448312847ab020429a

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xd19f4d54a9e42603, 0xc2d489143a006e28, 0xd3e1ae467af92201, 0x32c842910055,
   0x66708591742a07, 0x69108793292c24, 0x6ad2c843ad6463, 0x6591179bc14879,
   0x6ad33843c96479, 0x667085921c601f, 0x65700591e4620e, 0x6832c679c8b850]

def area1 : Nat := 0x149249b12370ce004b401c2240000003058000049110b458ed6dc41994351e20631400563c10440201cc0008401d6bd5d6

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x67af25aa74801f, 0xc6dbac2400e42210, 0x333842c8f22a, 0x333843c96423,
   0x666fa52258f224, 0x62d08759948e0e, 0x68eeb691908e0e, 0x666eb59184720e,
   0x66723639e48030, 0x666f879288c41c, 0x68d2c9133d7279, 0x658b24d9dcaa0e]

def area2 : Nat := 0xc356008041b08fd6541875504104863f0c30450008d39c000c9360984020082c01401863800a8020a00160b00108924218

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x690f354a58f058, 0x65700591e4d03f, 0x67adf6799caa1f, 0x646e55c9e48018,
   0x6911d7d3589c07, 0x690eb4b2507e0c, 0x683236aa00aa13, 0x658f1611e4aa2e,
   0xc05d896401547208, 0xd21dca24b1e0b034, 0xd0648b74b1c47836]

def area3 : Nat := 0x10a80080002240806b601800000018460021000000000000906d09b2848e6a8b08e501aca2423842400004000000000823

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,4,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,4,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F405

namespace Seven.GateStar.Bank

theorem r001143151 : AllLabels ⟨0,0,1⟩ ⟨1,4,3⟩ ⟨1,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs143F.fits Hubs151F.fits Hubs001N.sound Hubs143F.sound Hubs151F.sound true 1 Joint.F405.selected Joint.F405.complete

end Seven.GateStar.Bank
