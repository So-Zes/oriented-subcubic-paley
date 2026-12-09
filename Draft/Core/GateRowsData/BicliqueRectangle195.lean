module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs053FSound
public import Draft.Core.GateRowsData.Hubs142FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F195

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs053F.chart Hubs142F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x832395357388e23c, 0x8300abe32b9a3860, 0x4d552033561c60, 0x820074b650f55288,
   0x83ea4dc1ed08de16, 0x82a386139bf1ae2c, 0x828eb2f54a84a027, 0x918070344d55cc16,
   0x8c40caf6d46c7a2c, 0x9500b2d2eab8e627, 0x47a06a519626c1, 0x98672ca3880e26c1]

def area0 : Nat := 0x2a00202fe17bc03e00069

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x8dd40651e0166b0c, 0x8c448355446dae2c, 0x8e02e63a82b8a027, 0x8e05cc68c554de16,
   0x840794a033563860, 0x4a2a9019ba96df, 0x404ae449426816, 0x406dc2dd1cde16,
   0x4031b2eb5d3427, 0x844df131d94c48a6, 0x84558e21e14c48a6, 0x8c0a01a1d9c626c1]

def area1 : Nat := 0x1000cd00d24017c8404020076

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x55535732221c60, 0x679131eb7d7c88, 0x6a46a14b561c60, 0x4588a6ca9ca027,
   0x44edc2dd1cde16, 0x80c5002aa94d5288, 0x586fd711961c60, 0x8146001573563860,
   0x66c057e29ca027, 0x5c55231a84a027, 0x4e2a91abf1ae2c, 0x53606a13fdae2c]

def area2 : Nat := 0x2c0162089520015300d1300

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x4791c63508de16, 0x62a0350d1cde16, 0x809c4a914b561c60, 0x8f11aa9443980860,
   0x8d9d3526f8f40288, 0x80c50d4aa94d5288, 0x8412b3514b561c60, 0x821551b00b9a1c60,
   0x4eb521e37d7c88, 0x808606a573563860, 0x8c5146296a9ca027, 0x80c0334543fdae2c]

def area3 : Nat := 0x314100c0000000003d010ff80

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x8d5b8c481d1cde16, 0x423133794048a6, 0x40c042854604a6, 0x406026bab28b02,
   0x83c0caa6ba84a027, 0x450aa28508de16, 0x41136174454e34, 0x828071937bf1ae2c,
   0x43736174454e34, 0x421151226a8e68, 0x8280afd65284a027, 0x82006a31b508de16]

def area4 : Nat := 0x1798190d04040804008000060

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x414eca20913468, 0x44292510ba2234, 0x4e217a14714e34]

def area5 : Nat := 0xa02001801000000000000000

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : ((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5))) = mask 98 := by decide +kernel
  exact covers ▸ ((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5)))

end Seven.GateStar.Joint.F195

namespace Seven.GateStar.Bank

theorem r001053142 : AllLabels ⟨0,0,1⟩ ⟨0,5,3⟩ ⟨1,4,2⟩ :=
  Masks.labels Hubs001N.fits Hubs053F.fits Hubs142F.fits Hubs001N.sound Hubs053F.sound Hubs142F.sound Joint.F195.complete.read

end Seven.GateStar.Bank
