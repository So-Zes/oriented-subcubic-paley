module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs011FSound
public import Draft.Core.GateRowsData.Hubs511FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F910

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs011F.chart Hubs511F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6ad4e7eb918610, 0x65d1d59a28e461, 0x6ad006e2286207, 0xd59a8b33b8e43416,
   0x67d1d8ab918610, 0xd3a2ac64d8c83601, 0x63adc51188c20e, 0x6a2dc4e228c203,
   0xcda2ae3619b87604, 0x68cfd75a8d102f, 0x65d055698ca229, 0x600d4592486223]

def area0 : Nat := 0xd02f48ba30b48b0b2890a52040882008000fa2d188d80f48b967d4012c27d8f1a6e50d265c3081423b97862ed871652f09

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xcda2ada619a0c805, 0xb11568a228d43c1c, 0x69d0d5198c722e, 0x69cfd7230c6a17,
   0x68d0f6629c6426, 0xd3a4a9b3a0f47203, 0xd11ae92188541604, 0x68d0d61aace408,
   0x6acf56a228722d, 0xcda1a9b320d45e02, 0xd322ac9619ac7627, 0x66adb59988c22a]

def area1 : Nat := 0xd5a7565311f5eddd275ad0a28584d7a76c1641bc0b0e234218ea8592320ac000c201820a480828001c900000000aea8000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x65d1362228be23, 0x6a2d450188be0e, 0x600dc50a28c207, 0x66d1575b0cc63d,
   0xcda1a9b448d06406, 0xcda1ae55d1d8dc03, 0x60adc4f2186215, 0x628d954a28620f,
   0x6a4dc50188b61e, 0x6711a6e228c206, 0x68cfd51a38c01b, 0x6ad056e2ccc239]

def area2 : Nat := 0x820608004a0000002c108c6a402300009a000000000002080c03decd3984dfb08849259a7c48432c5fef44a3bda3254fa7

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x65d0572371568a, 0x610dc59988c207, 0x69d106330d3643, 0xb91a8a0311445a00,
   0xcfa3ac3519a05c0b, 0xd39fac3399204c08]

def area3 : Nat := 0x4428000200010200201080000000000000a0000000000010080092412006422d98c5230209241108800094880000001b41

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨0,1,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨0,1,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F910

namespace Seven.GateStar.Bank

theorem r004011511 : AllLabels ⟨0,0,4⟩ ⟨0,1,1⟩ ⟨5,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs011F.fits Hubs511F.fits Hubs004N.sound Hubs011F.sound Hubs511F.sound true 2 Joint.F910.selected Joint.F910.complete

end Seven.GateStar.Bank
