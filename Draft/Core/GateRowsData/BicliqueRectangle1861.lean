module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs202FSound
public import Draft.Core.GateRowsData.Hubs401FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1861

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs401F.chart Hubs202F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3368aa6cc218, 0x34e6a30c6218, 0x3367eb789e30, 0x3508ba7c6002,
   0x68a9b38180501e, 0x3509b3f9cc28, 0x3198bb155a30, 0x61ae8572b1145d,
   0x3188aa947a18, 0x66c9b3b0f05016, 0x3435426ce630, 0x34e8ab5c7401]

def area0 : Nat := 0x279a926a108a66e08a000219b862a98bb66e610564218a731c7bc565639af6fc29210065bd4a6e7abba7c6b95b77796

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3549bc78cc18, 0x66cfb73b11864a, 0x62aa34d8f4600f, 0x64cf33b1c0a202,
   0x5cac3331186218, 0x3368ab713628, 0x2fe692b0da30, 0x355a1b793676,
   0x315519b4bc28, 0x3006a2b4c02b, 0x3535527c6628, 0x31e72a6ccc3b]

def area1 : Nat := 0x1f3a008410c0827188425101fc635abcf6e101eeafcd2c0006d28000d92c000c20764b04720c3d0279cd710ef5f6d6ab8a

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x3364f228a618, 0x69ce16227cd451, 0x68d3e8d378300f, 0x66f1e4e1a84018,
   0x69d0d409bc6601, 0x66d15732ec7638, 0x30d6230cd428, 0x34e86988a230,
   0x2fd6f1e0ec5d, 0x351561cc9e29, 0x66d2672998ae31, 0x63cf06c9941601]

def area2 : Nat := 0x12500001e134a70000bb01728fc16a1bdee775af321d114950002d03000250910000005a0c000d52508100036839d24001

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x61ad768b0ccc02, 0x69cc5619408804, 0x606c3368f4300f, 0x692d34e1b83c18]

def area3 : Nat := 0x4004401000000040020000000000800500040060000000001a400000000000000001000000000000000004000000402000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨4,0,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨4,0,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1861

namespace Seven.GateStar.Bank

theorem r013401202 : AllLabels ⟨0,1,3⟩ ⟨4,0,1⟩ ⟨2,0,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs401F.fits Hubs202F.fits Hubs013N.sound Hubs401F.sound Hubs202F.sound true 2 Joint.F1861.selected Joint.F1861.complete

end Seven.GateStar.Bank
