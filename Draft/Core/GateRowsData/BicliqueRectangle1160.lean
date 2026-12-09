module

public import Draft.Core.GateRowsData.BicliqueWidths
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs035FSound
public import Draft.Core.GateRowsData.Hubs213FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1160

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs035F.chart Hubs213F.chart
abbrev Covered := Masks.Cover ⟨28,49,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd08de17, 0xa84a024, 0x16d224c04e, 0xc4d8465,
   0x1812985c24, 0x16b280ba27, 0x1a2a984c17, 0x1a6c09be50,
   0xcd62036, 0x1a2a844e15, 0x189b7d7e88, 0x1a2b253a27]

def area0 : Nat := 0xffffffffdbffcf01ffffdffde7c601bfbaeffffffb01fffff9ffff7901fdbffdbfdfff01fffffeffef2ff53c07a0003fb7ffbf9efbdbbd7fffffcdefede7ffffffeafffff6ff7ffc07fffffb7fefbffffebffffffffffffeffffaf3fffff7ff75f979f9c07ffeaffffffcffff7ffffffefe403fffff6f3697c07fffffbfdbebffff008da5d3ffffefe603fa93fffff7f379fff9fffb7dbabffffdbcffdf01fffffedfdfefffffbe3fffdfff

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x169224c018, 0x181284ba16, 0x16f9a4ba0e, 0x1a53f09e18,
   0x16d2209a07, 0x189a24ce34, 0x16d224662c, 0x19cc30de0c,
   0x19a37c6826, 0x1a5b049e1b, 0x1509404e0b, 0x1a14082e16]

def area1 : Nat := 0x1fdfbd3cb804ffed9cc4ea01ab45e00f7f231b280008c000a3840150002fb5fefde80fe47de7005676ebf5f2802a8c05f00d06b90000046ca0002300028ff7ef4000bfbf380013bf8000d17b93cb8000000000000000341ae4000013c067d113feeffb6c1889f7cc6ca0002300000751ae405df3ffffffa8d5eedfdc6b9dffc07fdb60044ea03ffffef51ddf31ba8d728c00001d77f901fffefce0006ffe037f71ae677f0000067d0015ee

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x16f9bcc024, 0x16d2691035, 0x1a53794c4e, 0x16c2689a26,
   0x17e2985823, 0x1a2c28da2e, 0x1a2a984a15, 0x17e2886816,
   0x19a37cba32, 0x1a6c4dbe65, 0x18135d7e16, 0x18a298ce17]

def area2 : Nat := 0x33fbb3a03fff01fff80bf7c00cfeec00001ffbffffffff77f96880ef7e8752bfc0340003ab5fe01f9c01fc07bfe02fd0eadff807ef5bff6bfffbfbf40000000000001d4aff00d00000091200367003d4744000ffdda00feecedefed00210002f0097ec000672803400b5e80bc7de807ad06de800000000000000002fbb3a03ffff6f5a3fbd00000000000001fc07bfe02f000002fbb3a03fbd00f1a0d01000000000000000005f767407f

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x188b685818, 0x1a2a84da1b, 0x181348b227, 0x1a51b4a22b,
   0x17e2985c11, 0x1a2c085c17, 0x169224c017, 0x18134c901b,
   0x17e34d8220, 0x1531b49e2f, 0x16d278d05b, 0x1a4c4c6807]

def area3 : Nat := 0x1fc06584bcbef0003edffa02265000000001efdd00174e00007c019bc0000000000000002dfba00000001efdd00174e000000000000005fff40000000279f01e6f750000000cb0900000000000000000fe000005e5c07f000002f2fbff80fb7ff97d1a5d7fd480ce8fe0005d7e5c07f0002b4c01ad400f3ae76b9e0007901d406f0003dfdff0f5ff75effccf6000000000000d7a5d79d73bde800032df78027ff01f617f2e03f800001797

theorem checked3 : Covered area3 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x189b29100c, 0x157a24c00d, 0x175a189e0e, 0x1812c82c11,
   0x1a2c30be13, 0x19a2242c15, 0x19b9b49e15, 0x1a1298ca17,
   0x18135cc024, 0x1531e49e26, 0x1a2b4cda26, 0x1a2c2cde27]

def area4 : Nat := 0x19c000c601bffcdfffddbe7c00000000000000062000338efe03b0001fc70000000000003ee600f4c0001fc0760002f800000000000007f01d8000fe3bee600f4c0001f731fff7401f000000000000000188000ce380000000000002339fffff4bfd4f800000b80086800034d2d3fbe1483a7f6ef9a0acdd1d170000000000007b7c28074fedffbe0083a2e6a00000000000078000200000000687fffd447c0000000000002001fff774bf

theorem checked4 : Covered area4 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x1531f4662c, 0x14d104682c, 0x1699f4942c, 0x188a24c860,
   0x1a137cf060, 0x1a2b7d4860]

def area5 : Nat := 0xa144000005804f0002800fe000000000000000000000000000000413001cbcf0002800fe0285100000160000000000000000000000000050a2209802e5c000000000000000000000000a144000005800001440155ed0000a200aaf680000000000000002b892abda000000000000000800ec000320000000000000000b090200000000000000000000000000000000000000000020b3b0200c8000000000000000a200aaf680005100557b4

theorem checked5 : Covered area5 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs5 (by decide +kernel)

theorem complete : Covered (mask 1372) := by
  have covers : ((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5))) = mask 1372 := by decide +kernel
  exact covers ▸ ((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5)))

end Seven.GateStar.Joint.F1160

namespace Seven.GateStar.Bank

theorem r011035213 : AllLabels ⟨0,1,1⟩ ⟨0,3,5⟩ ⟨2,1,3⟩ :=
  Masks.labels Hubs011N.fits Hubs035F.fits Hubs213F.fits Hubs011N.sound Hubs035F.sound Hubs213F.sound Joint.F1160.complete.read

end Seven.GateStar.Bank
