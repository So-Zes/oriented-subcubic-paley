module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs041FSound
public import Draft.Core.GateRowsData.Hubs212FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1680

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs041F.chart Hubs212F.chart
abbrev Covered := Masks.Cover ⟨2,196,33614⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a7439b2a953218a62d, 0x1a5c7204d561a14be1a, 0x1a95161adb5f1b8b629, 0x31287389b6a7428ec2c0a,
   0x1a24458e95429b8b42b, 0x19b3fda4be3713c7029, 0x199439b6d25f28d0a53, 0xd1e30d555198a62b]

def area0 : Nat := 0x108000024091902841384d0580060052a1654c871674d8190108000024082102840304fa780160052a9614c871e74d8318

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1a5c55aaa7381b49a1a, 0x19c44950a23715c520a, 0x1a5c659ac34da30861a, 0x1a74da1ce7551fc862d,
   0x19bc7a2ac6568d45611, 0x19b45200f062b0d0a43, 0x1a74e1fec63f96c5e26, 0x1a34da0ce75f1b87821]

def area1 : Nat := 0xc218600000e410d20c484d10800bb342400c210002008000000084000000006708440041884212180400608802

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1a8c55aa9b458f44c1a, 0x19c4518a9a2d94c4a05, 0x352a2445f2d53716ca604, 0xcde2aa935168581a,
   0x199439c4a34da30a614, 0x1aa4561acd5f1fc8c29, 0x17cb65a88c3f1f0a626, 0x1a3cde3ce34e0d45e2b]

def area2 : Nat := 0x2e832480282208200108818230084402c004e820000208000000000000008824000000200100202080434004

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1893fdaa9b3e1d8b625, 0x1a5c39ca853b16c9e18, 0x197c55a4be449b8bc29, 0x1a4c39fcee729e0b02d,
   0x1a5c39fad55aa18d25b, 0x1a84414475298d44a02, 0x1a3419ce9c389b86021, 0x19c46216b538960901f]

def area3 : Nat := 0x200802400100020000000000002400000000000000388021008a206800006209880210010006808a0

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x1a8b5538893d134421a, 0x19c449e09c3716c5e29, 0x1a246dd2e1622f8dc19, 0x1a9d12250c6aab0c029,
   0x1893555885300a44817, 0x19a4558e9b339685613, 0x3377b351326e2d1403204, 0xd0dfce0529b4bc29]

def area4 : Nat := 0x8c020000000000000000004401000001020c50000000000082800020012000000000082080040000001040

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0xd2e24de5e9cc7829, 0x1a851224d54e1f43414, 0x19c46200f34e14c5a21, 0x1a23c54e9b2d130861a,
   0x1a838928762b94c3402, 0x1a946a24e7569cc5a0b, 0x19c469ccd54d9b85a27, 0x1a8c01aa8b2f950701a]

def area5 : Nat := 0x908406992c248100484400000040000000000841040000000005b06892d2080004840401cb00000

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

def hubs6 : List Nat :=
  [0x1a5d0de0bd3b9d8b01a, 0x195439a89a3394c5602, 0x1a5c45aa95350dc3201, 0x18ab1950a74416c5622,
   0x19744dcca537178520a, 0x19c469e8da3494c5a0a, 0x189349586e2e9645214, 0x189b99bcd354244bc29]

def area6 : Nat := 0x2800880000000000042000000001080000000008002000a80000000000000100006180004000082000000004110002428

theorem checked6 : Covered area6 :=
  Masks.Cover.packed hubs6 (by decide +kernel)

def hubs7 : List Nat :=
  [0x19c46a00e83a9b8a62d, 0x1a3411b68a3996ca818, 0x197c55cad2529a4bc29, 0x19c46200e5581d87a2d,
   0x35182b7938883714c300a]

def area7 : Nat := 0x90600010401001000441000000000000000001

theorem checked7 : Covered area7 :=
  Masks.Cover.packed hubs7 (by decide +kernel)

def exteriorArea : Nat := (((area0 ||| area1) ||| (area2 ||| area3)) ||| ((area4 ||| area5) ||| (area6 ||| area7)))

theorem complete : Covered exteriorArea :=
  (((checked0.join checked1).join (checked2.join checked3)).join ((checked4.join checked5).join (checked6.join checked7)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨0,4,1⟩ true 1 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨0,4,1⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F1680

namespace Seven.GateStar.Bank

theorem r013041212 : AllLabels ⟨0,1,3⟩ ⟨0,4,1⟩ ⟨2,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs041F.fits Hubs212F.fits Hubs013N.sound Hubs041F.sound Hubs212F.sound true 1 Joint.F1680.selected Joint.F1680.complete

end Seven.GateStar.Bank
