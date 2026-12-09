module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs414FSound
public import Draft.Core.GateRowsData.Hubs453FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2508

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs453F.chart Hubs414F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x348791ac1c07, 0x31467a1cd613, 0x32c7d39cf255, 0x2fa79258f22a,
   0x3086c33d1c49, 0x32c791acaa31, 0x3337c2dd0680, 0x3339037564a4,
   0x3287c2891c28, 0x34875320f20e, 0x33e7ebc1b81c, 0x32b7a2008035]

def area0 : Nat := 0x41234320003400ac023002800000003914c01d6f2cec0226f00ac000000347c74f770a08fd65ad03c000d7d2f00bc0aa79ea6907e4411ffcbdb670089efe6afb98414d8f041dda0002e41ee6bf546352dfeb5f28a9fc07420000d10000dc33603c9a0000000000006ebe36fdd7be804000020800027f998ff7efe3a027ef4b04056d77cde1e26963f1afdebdfdf170dbee5bba1bf0ededb74c1d6f7e7a1fa686b69f792ff3517ddd37b7c98

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3016b154380e, 0x3167c33d0e47, 0x2f262258f24e, 0x34e98a38b218,
   0x2fa6b1e4aa32, 0x34e9d48d0047, 0x2eb59248a440, 0x62afd2c1303807,
   0x34f642dcf407, 0x31686b3d6e8e, 0x3337b3ad6449, 0x2f875b6cf010]

def area1 : Nat := 0x3c000423968680019b003d1b80000c00003c4ec076016db418400000c60003400140056eb3f80018a7ebdffc041c067cfee601100468b77f000004d6d53f000002ebfdcd4027c417beebc00362bbef59b01d607ff727bb0a159da4ce359a4008d000440000046001ef00223a3011da80015c000cd18006008c000fbecc007398076e742800c90b7b619051a08ffdd0c2af5366fec2f57369337f6e58a23491bbbaa141da4cfbd8c4808d043

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x3257c358aa1c, 0x33d75b0d3a40, 0x2f86ea382608, 0x3367d32cf242,
   0x34b79300f04d, 0x32a7c2dd0030, 0x34f873c0d255, 0x2f875b511c47,
   0x2fa792189807, 0x2cc4ca00c858, 0x33695bc93610, 0x333843750064]

def area2 : Nat := 0xa8a40df04600000140000000000000181030193ea5000060000008800002c64ba0410a9203a4cea688146092e511c0aaf8e9f52f6241a874b8d4f100803a4d0bfc55db9d2e718c00a04697689e2469864db546aa3400000449c182000088002001d20000000000001008bd385049805513dc0430003ae99000000325ff80be4fb0081ed963a7688004c0c3c14d40a9d2e5400601d7eff130d0000bec2a706d81976c8ef91a440ae742ac186

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x32b67b20f041, 0x34b963a9040e, 0x3447cbad3218, 0x333401645a1f,
   0x2f06b258aa3f, 0x34f962dcfc10, 0x33383ac94628, 0x59cc2461e03807,
   0x333642dd1c09, 0x34899c21705c, 0x2fa671e4f01c, 0x33d91ba82207]

def area3 : Nat := 0x77649072a01b9200013d100d600000158007aa00004e216eff5019a37801a2322050000089fd9049c4ade9680004644035b4651a700a753d92ed18c08d7dc1269fa88eeec8814f44463e500927eaa3fd09830410800204400ba02380000000000000356d66aa4a200000b00000870d5609fe921ad000041600240204542b608ee1aa0134524d10d5358ae82d804268cff470dcb55866fa08a153b233590c00084c591a80780

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x2f24b1e49c46, 0x33d99c21646f, 0x31675a650408, 0x3047a254d449,
   0x690ea4d244823f, 0x1791e4aa1c, 0x32b67a00cc47, 0x33d843ac6412,
   0x34f7bb2d2c79, 0x3327ca008e20, 0x32b84b3d001f, 0x3408abd0b010]

def area4 : Nat := 0x68d80000007424000460003a080001900d9c0940449ac91680200001f6cd62403ba300232bb240330040d0d40217bd6cec48077ce400743548036ba5ee0a11c8011f19d5800298024ebef90accd1071273d022b2440740000ec1c00088082e61e900000000000000000002d07800000000000001801400400001f6c685730848da274039868033e0801ea30138d0d00f41c80840a801b0640722522b9862007a0014ec1500188000e70e0

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x32b85b3d3280, 0x3337599c3a10]

def area5 : Nat := 0x2000004800000000000000001000000e000000000000000007424001260000002000000000000000188000a8480004c00010240000000034000003000009010006100000008000000007004006820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5)))

theorem complete : Covered exteriorArea :=
  ((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,5,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,5,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2508

namespace Seven.GateStar.Bank

theorem r034453414 : AllLabels ⟨0,3,4⟩ ⟨4,5,3⟩ ⟨4,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs453F.fits Hubs414F.fits Hubs034N.sound Hubs453F.sound Hubs414F.sound true 0 Joint.F2508.selected Joint.F2508.complete

end Seven.GateStar.Bank
