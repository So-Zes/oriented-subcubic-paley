module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs113FSound
public import Draft.Core.GateRowsData.Hubs251FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F239

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs113F.chart Hubs251F.chart
abbrev Covered := Masks.Cover ⟨2,196,33614⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x67b2371adcea3e, 0x1aa461c4e1571d4e203, 0x1a946d96aa4c9d47c34, 0x1aac71e2aa4b21cea0d,
   0xd55f0e0549604407, 0x1a947236e13a9cc7006, 0x1aac7230e2702a4e63e, 0x1aacf632e26f9d47c1f]

def area0 : Nat := 0x86010802600e93180098d6638000000000006203841208591d207401260369130002003204000000000090040004203481

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1a23e5c6cb3a91c4c02, 0x1a932d3273268f02c0c, 0x194c8de2e25bac8e20d, 0x1aa4bdf0ec712a4fc3e,
   0x1a941d927e3a91c3c06, 0x1a9465c6cf329447c13, 0x196c6de0eb571c45c21, 0x1a946dc4d7419c49406]

def area1 : Nat := 0xa1050072101f24088652281040001480000e1080008205084d2090804003808282190042000000000000cc28000c000000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x34b904059eb24699c9849, 0x355843a952642a9301a02, 0x1aa3e1c2c8571f8ea0c, 0x1a8465d6ce551d46006,
   0x1a94aa32e33b8f85c06, 0x3528db8990a9409d42601, 0x33d90441c6ca4c1c4de3c, 0x3338e3c9d4ae488c83e01]

def area2 : Nat := 0x100000000000a01184060000000000000c100006ec0000000052602585a40ad80b41e500000000000000000070085a4

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x32a85b89a2752d0a03e13, 0x34d91b8d7298389b8b40d, 0xd55c0a9359607606, 0x1aacbdeceb591c47e3e,
   0x199c6e0ee24a9f8ea47, 0x195421c6cb582b91c3c, 0x194c39ccb8489c48036, 0x1a94ea0ee73f11c3c0c]

def area3 : Nat := 0x218112c20022481c0438400000002200000d0040000003f682b00080000260208001488020000000000021000000000200

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x3489fc21d8ea5f2009437, 0x3528db8d908d401302602, 0x3549ec0990b74887c0a01, 0x34d913456a95469c42601,
   0x3338e3d9d4a94aa044413, 0xd4a36993c0e01c0c, 0x1aad49c0a93a0f87a03, 0x1aa4ae38e3571d4d03f]

def area4 : Nat := 0x860928028804002e401801ec00002280a9000000000002082202880240100400208000020800000000000208000fd30802

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x17c389a4a93f0f44e22, 0x19eccdf6e25b9687813, 0x1aac71e0e04d1e00c05, 0x1a048dc4712e0ec1a05,
   0x19d4be38e0551e02205, 0x1a548dc67c1c8dc1a02, 0x19ec79e4983a9403e01, 0x1a5c8db87c388d81a03]

def area5 : Nat := 0x1c01840610060000001400201840000000000000004710000551b014220a48400004029000000000000014d14000000000

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

def hubs6 : List Nat :=
  [0x1aac71b4c4571c4b00a, 0x1a941d947e2811c1801, 0x1a93e996783b9507c11, 0x1aad3246aa388f44822,
   0x191c6de2e5551c4260d, 0x19cc85c6a9401286c0d, 0x19e471d2ca501d4801f, 0x333873a58eb8522492240]

def area6 : Nat := 0x100008400000a41130400000000000000ac000000000001a4300021006110000121d38600000000000000000c004210

theorem checked6 : Covered area6 :=
  Masks.Cover.packed hubs6 (by decide +kernel)

def hubs7 : List Nat :=
  [0x3548338d52953a9b81a04, 0x34c9fbedc4b73a994a03c, 0x32991b89aec25c1c47c36, 0x34d9134540953e1c42608,
   0x3239139954752a8d81a01, 0x354a44719695388984003]

def area7 : Nat := 0x200000000000000000000000000000000000020000c3210c001a24080022140060000000000000000000d8c30c8

theorem checked7 : Covered area7 :=
  Masks.Cover.packed hubs7 (by decide +kernel)

def exteriorArea : Nat := (((area0 ||| area1) ||| (area2 ||| area3)) ||| ((area4 ||| area5) ||| (area6 ||| area7)))

theorem complete : Covered exteriorArea :=
  (((checked0.join checked1).join (checked2.join checked3)).join ((checked4.join checked5).join (checked6.join checked7)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,1,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,1,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F239

namespace Seven.GateStar.Bank

theorem r001113251 : AllLabels ⟨0,0,1⟩ ⟨1,1,3⟩ ⟨2,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs113F.fits Hubs251F.fits Hubs001N.sound Hubs113F.sound Hubs251F.sound true 0 Joint.F239.selected Joint.F239.complete

end Seven.GateStar.Bank
