module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs214FSound
public import Draft.Core.GateRowsData.Hubs443FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2478

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs443F.chart Hubs214F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6731476280602c, 0x69b25690d0621b, 0x688a651a186e08, 0x604d3471404e08,
   0x68cc95f9a4481c, 0xcf5d49a489a8c251, 0x68cf8531e0c216, 0x69ad260adc9820,
   0x68d458036cce10, 0x6953d85a449a08, 0xd39ead46426d0461, 0xcd9e8dc51208c859]

def area0 : Nat := 0x120e53995ff0cb125f4df052649712ab0dbd0665bd166f58d000062b0bb892e27fc4031bec1690dac5bb0ca06bf1e38f6f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x64acc609e09a10, 0xcadf0db619004e20, 0x668fd782086c30, 0xce186924313c300d,
   0xc456ea3350d45e08, 0x6470c752fcd210, 0x68cf44d228b026, 0x66d116d1605e0c,
   0x69cd358994be4a, 0x616bb341889a2f, 0x5f0f4511e8b22c, 0x68d04639b4b235]

def area1 : Nat := 0x24a40d6021a451047400014201d6841410104a80c6800810d5ffc4b41df54f300008fc0000e420200a2a3becad612dc7ff

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x628eb6ba650c2c, 0x694d261b050437, 0x694f878309427e, 0x608bf379402608,
   0x672db67a811250, 0x689027c2dd2437, 0x69af43c1a07e1b, 0x6692363aec8220,
   0x694f05d9a48220, 0xc5626db339004e20]

def area2 : Nat := 0x430800019ae10e00005350208659865a5be1240514539c4830000ddf000000015c014814e4dff1080000052010804a011d

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2478

namespace Seven.GateStar.Bank

theorem r034443214 : AllLabels ⟨0,3,4⟩ ⟨4,4,3⟩ ⟨2,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs443F.fits Hubs214F.fits Hubs034N.sound Hubs443F.sound Hubs214F.sound true 1 Joint.F2478.selected Joint.F2478.complete

end Seven.GateStar.Bank
