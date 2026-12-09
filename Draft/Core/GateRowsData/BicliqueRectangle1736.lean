module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs112FSound
public import Draft.Core.GateRowsData.Hubs134FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1736

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs134F.chart Hubs112F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x5e0e13b1987619, 0x3518d38d583e, 0x5e2ad2b8f83e02, 0x5cca8431347a2e,
   0x6a1468f36daaad, 0x6a74e89400ec3a, 0x634ac388ec5a1f, 0x6a119560f45014,
   0x6a70d7cb95543c, 0x6ab538d394781a, 0x6a95072aa8e835, 0x6a734881b84a04]

def area0 : Nat := 0x17c418ad27c51c002019b25a0083576c00006e894805245b606c25bb06245cf00005a1138649b100444304805a904a019f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6a2e0451d87a24, 0x636e55416c7e02, 0x6a3153b0ec2e13, 0x6a6fe54294ec28,
   0x6a91e700e81001, 0xd3952753317c0401, 0xd42711a72b495869, 0x6a11e569e0ca51,
   0x698ad4d14c5602, 0x63d1872b0ce617, 0xd2644de5107c340d, 0x630e1569d81801]

def area1 : Nat := 0x20004138c34b8b348da4023e2d0f2000cab100545000202191420088161000c36bcc42252810c200816832fc8423d28504

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6a117629d44a04, 0x6a7187090c6205, 0x6a318551cc4218, 0x6a10d709bc0801,
   0x6a32e72a78ec3b, 0x6a11b8836ca604, 0x6a0ac398f8421f, 0x6a91770aa0ec60,
   0x3518d2b0ea3e, 0x3518d38d5875, 0x355541d47602, 0x63d0d72a893874]

def area2 : Nat := 0x817a21a01050c40618401118c0ce000096891cb00319e809482d4098021828c821c0000200000063a0c300000008294094

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x6a52085b994a3b, 0x6a51c569bc0401, 0x6a71c6baa40802, 0x624ac380f8580a]

def area3 : Nat := 0x8002000000208000022800000000480020000000000800000000000082

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨1,3,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨1,3,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1736

namespace Seven.GateStar.Bank

theorem r013134112 : AllLabels ⟨0,1,3⟩ ⟨1,3,4⟩ ⟨1,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs134F.fits Hubs112F.fits Hubs013N.sound Hubs134F.sound Hubs112F.sound true 2 Joint.F1736.selected Joint.F1736.complete

end Seven.GateStar.Bank
