module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs231FSound
public import Draft.Core.GateRowsData.Hubs441FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F478

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs231F.chart Hubs441F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x18e398e63d, 0x33a8b1906028, 0x1aab90e601, 0x32e82b216687,
   0x1ab461c274, 0x1a9398e63d, 0x3538f190803b, 0x35676274c802,
   0x31880b64ec04, 0x3547ab84e873, 0x34ea3405ba5c, 0x353a7b555801]

def area0 : Nat := 0xd826293a42bb6d0002fd9e8c4b8e984f39bef3c000ee7fc03b83c8000003eaf0003a2da6bec039804801ddf4000fd7e50d0a2ae938023af30002e7fbeec5020403109f5b0000f5a2b6018002930027b8f0003f95ae7d6019ace99aeff6ca1fff7f792002613ce6fdcf4213b397b3cc072610010f7f7ce56eb7fff10066812847f753283ed1ff94000fede0085f4e1093dc4ffb0000104c4279dc0213bec2de00000adc00977dd4a47ef52df

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1aa460e43b, 0x32a8f3c5ca73, 0x316642745018, 0x3486eb0d4687,
   0x18c390e606, 0x18eb99503b, 0x2e64e9e8ec02, 0x35071b84e63a,
   0x1a82acec3d, 0x30f763a52432, 0x30d7ea910e5c, 0x32e6ea1c4420]

def area1 : Nat := 0xe69a41214132c2f41eb23dd19e61bac851651c9e42fd9d444e008630104a622e00be53790bee792c25043b41e43fb9de625956e3210002004911641588950612415041ec9000088961448c87b212405f04414273794b92bd28c100c2065018e8e18b79c6aaa0003fa94903fefc88202088082400000802d946925dbd402a1242883790fec75265e51beac000fac5240db2efef5fc520856c7f970002b2adff7fb98e68490fe6c1018b4ef9a

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x3507cb95123a, 0x33a762744001, 0x354933d9caa4, 0x348973758064,
   0x3487b3d48215, 0x350581cc8c3a, 0x33a929c87620, 0x3566b1ccc83d,
   0x3528c3952a76, 0x351a038d5a64, 0x33a428ec1404, 0x3537b3b0ec3d]

def area2 : Nat := 0x2ea3d96afb0769378d88600007095e726d2c2415967f7a0002c23ec2bff9ff7070cb49c000908a4321e9cd2070305500002b208cb3daf9a66f48bf2c00092c5470258bd517636d0b00023a20ac1bc3280288ab4d0000ba05001945d8845e975a50001d35c00500108057b1c4c4000344282222088007d469210000d203084c213001d353d80000afc04217a540017dc7ff1000210170844211005db10c140000e002a000002000200400

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x31d73320e64e, 0x2e6559ac7a32, 0x3548d398e64a, 0x2f4499ac4823,
   0x1ab394e202, 0x1712a0ec01, 0x1a9c695805, 0x35380aed5804,
   0x31e82b20f45c, 0x3538d0f40a02, 0x2f6732a08231, 0x3504aa08c43d]

def area3 : Nat := 0xb6c6ab9000210814a3b088e610104e2e248c424000c6252828414a984500000e020880ef545b51820000202400002205246e57e991800009a020cb9fc765b1e8e5540a425100bc6379536c6a9b010018c0020a9802005200000500a4aa401952612240000004f5339912533c9220b5a10000094eec0802061b78312802085b46e39325d2c8928c00000013d4a96ec977f3cb220c04800040290884021080c0820002204908e6840053040a2

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x32a8c3318873]

def area4 : Nat := 0x21000000001840000000000008000002800200000000000000210000618088400000000000000000262082000000000000020000018803200000000000088400000200200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨2,3,1⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨2,3,1⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F478

namespace Seven.GateStar.Bank

theorem r001231441 : AllLabels ⟨0,0,1⟩ ⟨2,3,1⟩ ⟨4,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs231F.fits Hubs441F.fits Hubs001N.sound Hubs231F.sound Hubs441F.sound true 0 Joint.F478.selected Joint.F478.complete

end Seven.GateStar.Bank
