module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs134FSound
public import Draft.Core.GateRowsData.Hubs214FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F324

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs134F.chart Hubs214F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd120ef4662282008, 0x67b14762993c6f, 0xc15e8b356228a208, 0xcd9faec491241001,
   0x62ad24d9e8682e, 0x19a4762cec378c0220a, 0x6a5196e268c445, 0x6a8fd6e1c06822,
   0x683398a3214060, 0xcba35056a1e8c220, 0x68d0c63a791410, 0x668fd762a8c661]

def area0 : Nat := 0x2610ca0daefddf561fa9fd6e721900000007e480001ff1c1c17b3118d6d37ca47105a258f40900000000021000086f03e8

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6ab0171a88d216, 0xd465cdc599a8b210, 0x688f4449a07e24, 0x673146fafd4067,
   0xcae00e2519acca49, 0x66d15649a4b217, 0x66afd6e3046e20, 0x69adc5f2007c03,
   0x6ab0e6a220a208, 0x68b027619c8030, 0xd35faca53200984a, 0x6731350220c228]

def area1 : Nat := 0xc28900400096d1544b00c0005110000d594000a008192ebd79bc2a41f74a313a9ea73c0000218964a30d2d22000c50

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x69513790dc2e08, 0x68b0d749d47830, 0x6a911672a51431, 0x688f86929cde27,
   0x6ad0572304f408, 0x63ae449a489227, 0x65511662b91441, 0x68afd6e1d47830,
   0x66b1460a291006, 0xd1616cf51a451a36, 0xd1a04ea74afcca40, 0x66b14501803006]

def area2 : Nat := 0x502207005000004164330914104000000000000004412242dfa953600442865001a42402000000000005ea0e42490702e

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x688f54d248aa26, 0x6970b679d4c206, 0x696d4571a8c020, 0x68d196e2692435,
   0x6951d7a2cc7210, 0x636d74c9342c0c, 0x6ab15693282c00, 0x66900631945e1b,
   0x68b0b6a280ce2e, 0x6a5196e2691431, 0x694e24f234ea06, 0x6950c63b04dc51]

def area3 : Nat := 0x18242022b2944bca03088000000000240420a00180782513d0000020849b104008393c4000102400000404011208001

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,3,4⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,3,4⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F324

namespace Seven.GateStar.Bank

theorem r001134214 : AllLabels ⟨0,0,1⟩ ⟨1,3,4⟩ ⟨2,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs134F.fits Hubs214F.fits Hubs001N.sound Hubs134F.sound Hubs214F.sound true 0 Joint.F324.selected Joint.F324.complete

end Seven.GateStar.Bank
