module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs113FSound
public import Draft.Core.GateRowsData.Hubs235FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F232

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs113F.chart Hubs235F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x355792c8e20f, 0x2fb71a008006, 0x31c79b88fa0e, 0x32990c21e455,
   0x33384258620b, 0x33e7a2990055, 0x32c85a99024a, 0x5e6a91a8d03801,
   0x3337ebacae0e, 0x35267a60e222, 0x3256e33d0055, 0x2fa61ae4f220]

def area0 : Nat := 0xdeadd8b3fee7fbce291b856c5f83148c4908c295b9d20c000942f5c37fcf58b5caddebf32cfe37cac682c4ac100620b5cb

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x32c8e188aa1e, 0x32d792391457, 0x61ad1401d8500d, 0x32c81b88f058,
   0x32167a582208, 0x326842c92427, 0x3218e3456475, 0x32d78258e258,
   0x2fd7d3ad240e, 0x32c5d1004410, 0x35457238ae07, 0x35579aa88e07]

def area1 : Nat := 0xefe5fcf2a30fbcdc36dd792ec8083ee338fff3c0908a2bfdb3201088aa204081420940d2edb88040228a16005f2f264408

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x33371ae95244, 0x3529e421023e, 0x308652c89a0f, 0x3368dbacfa0e,
   0x678f25519c2206, 0x6a921639544405, 0x69b214b0801003]

def area2 : Nat := 0x501961344464002000800209040000000080008425f44000838b92429496c41e419a60e000003f00785ae83f8dfcab060

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,1,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,1,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F232

namespace Seven.GateStar.Bank

theorem r001113235 : AllLabels ⟨0,0,1⟩ ⟨1,1,3⟩ ⟨2,3,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs113F.fits Hubs235F.fits Hubs001N.sound Hubs113F.sound Hubs235F.sound true 1 Joint.F232.selected Joint.F232.complete

end Seven.GateStar.Bank
