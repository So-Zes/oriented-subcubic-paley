module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs005NSound
public import Draft.Core.GateRowsData.Hubs110FSound
public import Draft.Core.GateRowsData.Hubs143FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1071

def table : Masks.Tables := Masks.Tables.stored Hubs005N.chart Hubs110F.chart Hubs143F.chart
abbrev Covered := Masks.Cover ⟨7,196,196⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xa262a9b, 0x9a8a218, 0x9755715, 0xb2a389b,
   0x9aa6c18, 0xb0cd418, 0xa8ca218, 0xadc1051,
   0xa54d430, 0x840ce51, 0xa79a828, 0x8818e6a]

def area0 : Nat := 0x6102f637f8f6c3990d840db0ef63630a643000000000900001690000fef05208cb2fbc1483b2c129000004900000090b483ff29491293dedbd64fecf7b69491292f593df000000000002b51ad400000006b5000000000000001ad42b50ad400900007fd1ad6fff95e2eff3ffc578bb6e7399ad42fd0ad44c940006102f6b7f9ffefbdad840fffff6f7f9ef4b4c940004d87bcfff7dad65fdfffdffffbcfffb7be75fd7fdf7ff5bd6

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x9c8a228, 0x8e5a828, 0x995e818, 0xaec7218,
   0x94ce430, 0xaac206a, 0x9055628, 0x9b00ac3,
   0xc527239, 0xb90cec3, 0xa2c20c3, 0x8ace451]

def area1 : Nat := 0x5fd6bd2ff6ffffdf7fdfffffffdbfffffffce7ffd71ed0000ffd40007dc67b6ffd77d5ffcdf71dfd7b610e50000ffd40000003fffffffdffce2fdebffefffff7fffefce2ffdb16d0000fefff7ffffffbffeff9ddffefffff7ffd0bbefdf59fefd886fdaee2bfde6d2bffefffbfdaff79ffeff6bfeac000ed84000fffdd2f7fffffffffffd5ef95f7ffffffff00039c5fffd886beffffbffeffffeeffdffffefffbf7fffebfefffdb1ed0401

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xc7472a3, 0x8d8e4c3, 0x9a9a828, 0x978110d,
   0x8815c6a, 0x95504fd, 0x9e86ea3, 0xace6c18,
   0xa88a218, 0x930d430, 0x8e55336, 0x8e62aa3]

def area2 : Nat := 0xffc7fdb0003ff9ffefffbffeffdbafcbffb0003ffb5f87ffbe397ffffdb7ff9ffeffffdb77fffbbcfff9e7b7ef9e987ffff7cfd27ffeffb3f18fff9ffe7ffbffefff3e087fb1eda7db276cbffb620bffbff6f6dbdb67fdbf6cbffb00036d90003ffbe987fd9f987fd9ffe76d9db67ff9b987ff9f8c76d9e987fd9e317fffc437ff9ffefffffff7fffafcbff9e737ff90003fffffc4000ff64b604f83bfbffeffd9efa7ff3f8c6bf27fa69b0

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x9c66230, 0x9666cfd, 0xacce228, 0x98c7218,
   0x9323aa3, 0x99ca230, 0x9480d0d, 0xa018ec3,
   0x9658efd, 0x9d62a9b, 0x9ca6230, 0x8da8818]

def area3 : Nat := 0xfff6bd8bff80007fdaffeefecfdebffabfafffebf8bfeafdc3ff00003af00001fd2ff4afc04949ed2bf01fd09603ee0594ffffbdebff81a46f9afdeef2dffea7bb9ceff7fbdaafaaffc1fd3e5316d01a41fd3ff7afc05b49ed2bf01fd3f730483ff7ffebed73ae80006b1b6530001ac600018c6eb1be533ee3e530a4000000000001ed27b48a400009ed22901ed000000000003fe0000bfe9b681fd2ffeafe8bcabffbbfa1fd0960bfe8b68

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x948d428, 0x9960030, 0x9328c9b, 0xac07830,
   0x8423651, 0xaa4ce51, 0x9298e6a, 0xaace430,
   0xb90e4c3, 0xb915628, 0x8d14428, 0x8d5e018]

def area4 : Nat := 0xfecffffffdffcffffffdffffffffe77fffbdf77fcffffc000fecffffffdf9cffeff9dffffffffe77ffbb4653fcffffc000feaffeffffffeff6ffdffff1fffffffd84416d3fc7ffbffabffefffffffffeffeff9dfffffffffffffbf4653feffffffebffceeb3befee4bffffffffefffff36dbfffdff6fe9fecce60feafd2bfebffebfdafecf0003f6bfebef4bdd26749feaffabfecffffffff9c7feff9dffffffffe77ffff4653feffffc000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x98cb030]

def area5 : Nat := 0x1a480001a58000000069200000001a58000000000000000001a480001a58000000069200000001a580000000000000000000000000000000000000000000000000000000000000000001a480001a58000000069200000001a5800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a480001a58000000069200000001a580000000000

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

theorem complete : Covered (mask 1372) := by
  have covers : ((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5))) = mask 1372 := by decide +kernel
  exact covers ▸ ((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5)))

end Seven.GateStar.Joint.F1071

namespace Seven.GateStar.Bank

theorem r005110143 : AllLabels ⟨0,0,5⟩ ⟨1,1,0⟩ ⟨1,4,3⟩ :=
  Masks.labels Hubs005N.fits Hubs110F.fits Hubs143F.fits Hubs005N.sound Hubs110F.sound Hubs143F.sound Joint.F1071.complete.read

end Seven.GateStar.Bank
