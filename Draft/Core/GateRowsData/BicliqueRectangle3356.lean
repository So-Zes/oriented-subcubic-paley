module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs303FSound
public import Draft.Core.GateRowsData.Hubs345NSound
public import Draft.Core.GateRowsData.Hubs442FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3356

def table : Masks.Tables := Masks.Tables.stored Hubs345N.chart Hubs303F.chart Hubs442F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x107cc168ea264112009, 0xa8921445b931a409, 0x10797c45445b931a409, 0x8465a91282dda409,
   0x1470727b1448931a409, 0x105c8c1e8f74136120c, 0x12686e6b2225a114209, 0xbc0468f9e936120c,
   0x108bb898b0484ee120c, 0xaf27a8f3c136120c, 0xa8144da2248d0809, 0x105aea132f7417d6811]

def area0 : Nat := 0x8c9ba45fbbda000000000001

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xba0f0b1771169a0c, 0xc7e52b1821eddc09, 0xa756042821eddc09, 0x8891f3c3d936120c,
   0x1078fe88ea3c136120c, 0x86d62c761410f609, 0x9284d316542d6811, 0x84962c761410f609,
   0xad87f29849eddc09, 0xb40a8784cc529a0c, 0x92c8aef3ba56120c, 0x839db2151128fc0c]

def area1 : Nat := 0x808e43340001e202c4380479

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xa1a62a09ebcc9a12, 0x836125fa22dd9611, 0xa265a91282dda409, 0xac488ba911e1a409,
   0x91e529e22ba0f609, 0x84e62c75e410f609, 0x99298b4229eddc09, 0x103929deaf32d36120c,
   0xc0cf0b1771169a0c, 0x105a01a03761508f609, 0x8396265784ee120c, 0x95174842142ddc09]

def area2 : Nat := 0x2c6100c00000000448f221087

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x11f8392f1426535dc09, 0xb3a49445a1eda409, 0x9308929849eddc09, 0x15d3443b224c92a840c,
   0x9216f3991264fc09, 0xc51a14c229eddc09, 0x92cce5777cee120c, 0x10993254ca46cbca812,
   0x8fe56563ec129a0c, 0x10890258b78a19ddc09, 0x85e5442581eddc09, 0xa4090bc821eddc09]

def area3 : Nat := 0xc0000042002139f1c59780

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x1071012a65252c1dc09, 0x82c94b1a619ddc09, 0x23f0f3383e36821eddc09, 0xc845e425a1eda409,
   0x10e89884b179c10f609, 0x9145e5068c10f609, 0xa7a7323281e1a409, 0x9287eb45d1f5a409,
   0x82dae56779a56811, 0x20f1fcec9c58921f5a409, 0x90960b6281f5a409, 0x89968f051128fc0c]

def area4 : Nat := 0x1b1401080062c5c8000000001

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x11f8750d23281f5a409, 0xce8fcf85a1eddc09, 0x855961d32d36120c]

def area5 : Nat := 0x6000000000000000006880

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : ((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5))) = mask 98 := by decide +kernel
  exact covers ▸ ((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5)))

end Seven.GateStar.Joint.F3356

namespace Seven.GateStar.Bank

theorem r345303442 : AllLabels ⟨3,4,5⟩ ⟨3,0,3⟩ ⟨4,4,2⟩ :=
  Masks.labels Hubs345N.fits Hubs303F.fits Hubs442F.fits Hubs345N.sound Hubs303F.sound Hubs442F.sound Joint.F3356.complete.read

end Seven.GateStar.Bank
