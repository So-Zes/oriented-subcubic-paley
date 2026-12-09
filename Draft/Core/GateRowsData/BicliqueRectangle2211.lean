module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs023NSound
public import Draft.Core.GateRowsData.Hubs201FSound
public import Draft.Core.GateRowsData.Hubs311FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2211

def table : Masks.Tables := Masks.Tables.stored Hubs023N.chart Hubs311F.chart Hubs201F.chart
abbrev Covered := Masks.Cover ⟨7,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd19faa3, 0xc54c218, 0xcd9b828, 0xc35886a,
   0x17eb94600d, 0x1311449a28, 0x19b0fc6218, 0x1a31d83c18,
   0x1451409e18, 0xcda2a9b, 0x16a1847e18, 0x154a286202]

def area0 : Nat := 0xfaeffd5fdafff7ffe7fffffddffdbffe7f6ada55f5b2cfff9feffdcdfdaffb3fdf7f6ff24df69bdae692edb718db2cffedd6cff57398bfff7f6ddfedfd9ff737db7ff00015fcdfcf653de37dcfefbf5a1efbff6df31dbefbda4000edb79cf631bfedb2dded7f79ff7f7f7cd3de319ed7b49e3184013dfff39fe77f2dfed7ff9ffff7f7cd3df359ed7b49f7db4013dfffbdfe77eeffd4dfdadd20fdf7f6fa249f69bdae292edb718db6cff6d

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1541445012, 0x1518ec500d, 0x19b1442e16, 0x14da28620a,
   0x13f988a230, 0x145184820f, 0x1a2bf4c403, 0x1351445016,
   0x1621b0d418, 0x1451849818, 0x19b30c6213, 0x1441446002]

def area1 : Nat := 0x8001bdf7fdedb77f5ffbd3fd1ed736d2db5dc56ffc2901a13a021248ada07b6bff8ffc9ff0b683ff269a9e785b4eb30400dc35d09611b51d8c6371d0218840000271cdc76596601b50da089211f8c4db55a7d7b516d961116d0401ca3d7b4fabd211a089308bfd6db42f7afbc3fd8e5036d2db49e7bffcfabc000a021248ada06b2bff8bec8920b683da269a9e78000eb30400dc35fdf7b5fd0ffb7f50d2b19ed70002619dc66bce691bf1f

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x19b4787e31, 0x16a1803001, 0x14d94c5008, 0x17ea8ca20f,
   0x194a8c7e28, 0x174b70c208, 0x1a71248218, 0x16e1a87802,
   0x16a2bc6004, 0x19b3cc300d, 0x18a9888810, 0x14d988702e]

def area2 : Nat := 0xce7dbea6da66beefe9b689a69bea7da629aefe80009a6b92d874db796fae6716da5b788147bea7fe76516da04208503ab3eaeffb32d83ffbfbedd209eecef23d83ffbef685289a6bab3ed35f786fadf747fe1b6a8febffaffadffa6da01282feb92decb7821298052429c052004a0a603d803382100528000392dac21240248865049041128e68000a4496510000000aea8000800df796da56717de5b690205f797da56516da0000800fff3

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x162228a201, 0x16e34cc208, 0x154a3ca210, 0x18c3506009,
   0x1a81a8300b, 0x18aaecc410, 0x16a1a08618, 0x1369843002,
   0x1a71b43006, 0x19b370c408, 0x18aaecc40d, 0x16e2186201]

def area3 : Nat := 0x8000f41238840118249666310f41208aea308209c46110000cd036413f985b1f944da616c3e51369aff30000d200000100e98f641ff8cdb5f944926924be51e49eff70000d2500030018a68210a0080008e6a29a082000000003088a680000000210e29fdc7ffbcd25a826967f71fbce24827072823de76110000a309f61eba8d25b9a5966e39bfcbf68efa729209c4e3188208e68210b6985209e6afbe1ca000016907288a68d200000310

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x19b30c6201, 0x16a1803003, 0x18826cc404, 0x18c350600f,
   0x19b4543013, 0x19b1445013, 0x14d188a213, 0x18a9a86217,
   0x18a8e06218, 0x1a71889418, 0x16e228821e, 0x154a28a21f]

def area4 : Nat := 0x80056c32f1b4e76f0992cd29dfc3b69800044234a6c0054c38825ed7675b6ffefbabbcfffdec7befa699efbace688654c300200882820420082000082202081082008000208800000008825ac6eb18403ef7a39ccc31ac61612308ef78000e824603a009240a31a4a74da132cf399b409eb96400003ce6a00800088256d32d436dbefab91cda65fc3ace2699cca1000c8654c38921e51e102741df6779cc823f5300023088a61000e920240

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x1519b4c220, 0x14d9405001, 0x17fa8c5001, 0x16a2806201,
   0x1a71443002, 0x1a64546202, 0x1869a86004, 0x16f9a85005,
   0x16e1dca208, 0x1a32691408, 0x1a81a83009, 0x16a1a8300b]

def area5 : Nat := 0xc5358457f907501912de8fff5ec426a3ffdd525cd50000140a4a0000ffc0f601942dbca6b0640fff2f6884209b40002920c4351053090c200c103098e30c0434a230c84213850000000800882034a4d298828d29082800034a4000bcac0000000c21e28d240fd84c300d809a476dd240ff900004484db4b68e8200000000000000000000000000000000000000000000000000840000036c07601942db0248064036c0f6000009b00000100

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

def hubs6 : List Nat :=
  [0x1a31843010, 0x1a81a83012, 0x18aa6c3e18, 0x1a33ec7e18,
   0x1621a88218, 0x17124cc218, 0x1621b4d418, 0x19b1c4501e,
   0x19b0fc6224, 0x19b1406828, 0x16226c7028, 0x1311448c28]

def area6 : Nat := 0xdebd6593fcbfff7fe5d3e7ffded1b6dcffccca4db5dffe4ad969540136925a51900da41484240b6943a4000040100035a5882104035c0ffc0ce1d343ef0c5034c0ffc8ca0db40820000400565929016d57b4510c5b55ed100004944424594594400892d5ecfb58bdf56b59d263eddec6b69cff40000fbf10424a5e4cdedfbd8df717b5ed2f5b5ded7b48c000442438effccd29040100016901a41800da4048000016903a400000000001104

theorem checked6 : Covered area6 :=
  Masks.Cover.packed hubs6 (by decide +kernel)

def hubs7 : List Nat :=
  [0x17ea606230, 0x18aab4c433, 0x1a32288c41]

def area7 : Nat := 0x18c200027489d20708020bfca00000000000000000274800110042000000001218c06500008000184001339c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043198446100480091218ce759a4082001840013bde6308000430984061004800900000e309a40020000000038c2630800000018c200027489d20708020bfca000000000000000002748

theorem checked7 : Covered area7 :=
  Masks.Cover.packed hubs7 (by decide +kernel)

theorem complete : Covered (mask 1372) := by
  have covers : (((area0 ||| area1) ||| (area2 ||| area3)) ||| ((area4 ||| area5) ||| (area6 ||| area7))) = mask 1372 := by decide +kernel
  exact covers ▸ (((checked0.join checked1).join (checked2.join checked3)).join ((checked4.join checked5).join (checked6.join checked7)))

end Seven.GateStar.Joint.F2211

namespace Seven.GateStar.Bank

theorem r023311201 : AllLabels ⟨0,2,3⟩ ⟨3,1,1⟩ ⟨2,0,1⟩ :=
  Masks.labels Hubs023N.fits Hubs311F.fits Hubs201F.fits Hubs023N.sound Hubs311F.sound Hubs201F.sound Joint.F2211.complete.read

end Seven.GateStar.Bank
