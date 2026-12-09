module

public import Draft.Core.GateRowsData.BicliqueWidths
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs023FSound
public import Draft.Core.GateRowsData.Hubs501FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1145

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs023F.chart Hubs501F.chart
abbrev Covered := Masks.Cover ⟨28,49,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x154a28c218, 0x17eb50e030, 0x154a8d1418, 0x18a9885006,
   0x1519c0a228, 0x17ea44c228, 0x16e1c49a30, 0x16226c983c,
   0x16a280d451, 0x195b706e30, 0x1a31dcc228, 0x17e8dc6a18]

def area0 : Nat := 0x7efcfbb1e7dfbffe7e7c66f3fb7e7ffbbd6ffd7ab7efcfaf7a354a552f56bfffeff7d6ef7fffffffffffff46890a24e8d1e8d1be6e7d3bf9fa7ffbfbbfffff7ffefdffffffbfdf5fbdfffbefff8d5efbf7e7df846f5efdfbf7ebd7bffff9fba7effffe5dfeddffffffff7ffffbffedddab7ebd7bfe5ebfffbfeffef5cbf76f5fbdbb346dd3a76743877eb5f9d7e7e9ffefeeffd7e7efbdfff4bf3e7d7a72ede7cf862e34397e6ebdfbffeff

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x151a20e228, 0x151a287030, 0x19b2086203, 0x16a1a83013,
   0xa6d1430, 0x17026c5e18, 0xd18d449, 0x19c9d8c208,
   0x17ebd0c406, 0x163a8c6a30, 0x1a33c04218, 0xc351410]

def area1 : Nat := 0x3c68c0e78b1c08950616ab267d947e45c1aedfffddbf75efdfef9fb7706bf6a008802815ebffffffffffffbb767cf8a9efdd9554c58bf1fdedf7efdfbd4600103162c31b3284caa14fdf669993726bd1ab54617ab2e7ef7bbd7cb9fbd7b7debe7cf5cf952454e871d1b5469dbb3678fae3cfdf9f255a1d6ae0c346f7fad7ffe5de7ffd73f7e3ef26501000218366d51a7eecd93250e917260e75ea77ab873d7bd7ea57fb8e7d7bfde3e3cf5

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x19b3105003, 0xc14a228, 0x15c1a4c228, 0x1a31b86218,
   0x17e9847018, 0x16fa84f026, 0x1a33708c28, 0x16228cce28,
   0x182350c030, 0x1692287818, 0x18aaa90c31, 0xbd0c441]

def area2 : Nat := 0x852a55a85aad77fcd3ff7efd638f9f7e36fb791245e2938f1015a24e23fe8d73dfab85ef7abdfff7ebffbf9bf4efddfbfb001a2df01fe89528d06857a1014e897a16ea05eaf78b5fbd78f2e7df8daed8000000000000e957a142b52a76f3f8a77ef797685ca376f9dfbbdefc7ef5e7cd9b6c357ab7ef3f1e3ffa63f57fd5afdebcbb002513a744a94eb542f5aa74afdaa17ad59f7c78a1f7db97abde2d7ef5c6551b00ad5ab2ed0b142eda2

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x16e30c6205, 0x1a33d03e18, 0x18030c7018, 0x1551e8a228,
   0x16dac09a30, 0x17ea487018, 0x17e9886830, 0x1a71a8a238,
   0xbf57661, 0xb51666a, 0xc35d8a3, 0x1a33714603]

def area3 : Nat := 0x7cfbf3668e9721610d9c38680000000000001fdffdce8dd2d0000000000002160018810083fbffffffff5e00043050a1807af1e0446e067f7fffbb534bc000000000001a5809f3266ac4c0b3366889107059132344836b45bf77fd5b95ae5ee15aa5cbc3275c6910676b9fbe7ee9e4e197af5cf1bafa4fffbefaf46c033146093c9c32f5eb9e373f0cdd71a64f8dac7ee9cba791924eddb746a56891a856a972b1cbdd1a443172e7cf9fb85

theorem checked3 : Covered area3 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x19b2446204, 0x14d9882005, 0x17628c9208, 0x1579c0c208,
   0x16a1e86011, 0x1619a87018]

def area4 : Nat := 0x74e81020068100000000000000000000000018081881a003840c8d21d041c00000000000032327d87eb570e9d1a05a0d3a0000000000006464fb0fd6ae101030034007000000000000000000000000040000200000012204881aa5409113642d5aa048812206a95040444b4a030200222485010009113652d5ea880000484020400000000000012226ca5abd5101112d280c080000000000002440914355aa000000000000101112c280800

theorem checked4 : Covered area4 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs4 (by decide +kernel)

theorem complete : Covered (mask 1372) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) = mask 1372 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

end Seven.GateStar.Joint.F1145

namespace Seven.GateStar.Bank

theorem r011023501 : AllLabels ⟨0,1,1⟩ ⟨0,2,3⟩ ⟨5,0,1⟩ :=
  Masks.labels Hubs011N.fits Hubs023F.fits Hubs501F.fits Hubs011N.sound Hubs023F.sound Hubs501F.sound Joint.F1145.complete.read

end Seven.GateStar.Bank
