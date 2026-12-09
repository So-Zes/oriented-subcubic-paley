module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs240FSound
public import Draft.Core.GateRowsData.Hubs351FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F494

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs240F.chart Hubs351F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x19ccd61c36, 0x1a84a8e836, 0x1729d84820, 0x1a9cea349e,
   0x1aa39cde50, 0x1a9d2cde4a, 0x1ab5087836, 0x1a44d1b405,
   0x1a632982aa, 0x18ebf0e265, 0x17fb5c5e2e, 0x1a8c09aec8]

def area0 : Nat := 0x631902041006ff6359df71bfc00044b1401dffc228b7f822a6318000000377f7bfd9fffdffcff4000848cdbbdff77fc84cb09c5b4000177d210310d74bec7f0002c7f7d6c0005156c7f61a55bc2123f7f08e117dfdfc0002da088620151547ff0b6d00000000002ffe6023dbe7bac0000000000e5ffdff65fbdff00000002929a49615896271bc0003ffcaeeefffd0f7dfffff0100000235b19fc434c52d67c0003fe800000200002da0b6c

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1a8b51943d, 0x1a6520dc02, 0x17e3859c73, 0x13b1404822,
   0x1a83e9ae6f, 0x1a83691277, 0x18e440a039, 0x1861ccb836,
   0x18c35d2c50, 0x1a120ce83d, 0x19ab88f82e, 0x172aa9506f]

def area1 : Nat := 0x2425bd17db5ff15d022802014d2bffb5befffc00078bfeff0000000c7ebff91550109863f4db0000000229a55d7bfa5ff431612c00000001007eeea28b6db00035fe936c000539f2dfc31cfff0002ffb0000bffc33c000d7f45f6f7fc2fc8fc98d665c27be9fff77f8aea67f444110957fc128dffe2ff47ff7ff494400090ba6fe431a42e0310000000263ef0fc00090bdc174145852d7dd55f00000d2705c9481cc40007dfc00016d5d79

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x180b48d05d, 0x1a6389be9e, 0x19aab50604, 0x1a1368c803,
   0x1a5375943d, 0x18c368ee73, 0x1a9d01ca17, 0x2e7732a0ca63,
   0x1a8c4dec65, 0x18d298a032, 0x1a39bc3617, 0x1962a0de50]

def area2 : Nat := 0xe5fa023c9ed85e0003101c9fc96200032ffeffc000cbfc0002730000800d001000310d0002bda8c2229eafe8000affa30871fe0218afaebb000239a9d7796a0d022322008000edee358adec3650002dff000312f0d54000a110536a9302000002d14000229a14cf2cb108a3be8a68000e0ff75dca7e53fca7f75f000229a150129b1f4b39e9f6c0008ffc000b08c2968fffeff1146012dded77f1ddb35dd95c000a0cc00028e00004b2aa79

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1a4368d234, 0x18c3b8ec50, 0x1a828d1201, 0x354a9cd4ca1a,
   0x197b85b22e, 0x1728ec2e08, 0x170368e465, 0x1a5b29409e,
   0x1a2ab5006f, 0x18eb29506f, 0x1a835d5636, 0x188390de01]

def area3 : Nat := 0x29e196500001ec09a10652ff200825a843089aa29a210c97ac4742bb14667ba4c4473944270c6cbf8000dfff2decb6c0000002a612088000808a804e4bf45b49dcc21c9fc2da0a4ba77f5ffb7f31c37ff0b697ff000125521982b020c822849d42f000020098aea2208a6a2be0ad2001b0dc0008a68004b08ec23c3180008a6910fcb7b2de0000000b9fe29e000e022bbfee7f0942c738af88520923eb7f9cc0400000000820c0400000802

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x1a63a5ca02, 0x16baa91850, 0x33589aa53c3d]

def area4 : Nat := 0x4e000000000000000000000110900000000000000000004047fc000000000000011ff000000000000000000000000000044340000000000000100100000000000000000000000000000000084000000098c800000026630002403000272a000000000000001001004000300d0000000000240b148252b000000098c8000000000094ba00900000000250400000041082ec000990c0000000000902c080

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨2,4,0⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨2,4,0⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F494

namespace Seven.GateStar.Bank

theorem r001240351 : AllLabels ⟨0,0,1⟩ ⟨2,4,0⟩ ⟨3,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs240F.fits Hubs351F.fits Hubs001N.sound Hubs240F.sound Hubs351F.sound true 0 Joint.F494.selected Joint.F494.complete

end Seven.GateStar.Bank
