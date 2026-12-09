module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs024FSound
public import Draft.Core.GateRowsData.Hubs143FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F394

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs143F.chart Hubs024F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x13b1112b20, 0x129a0654b8, 0x11cb39ed3f, 0x100c2dc532,
   0x1012fc7906, 0x101c6ea446, 0x103382aa94, 0x101aba388c,
   0x163cc8e2b5, 0x1208feaa94, 0x11c9f95cf9, 0x11cb2eaa94]

def area0 : Nat := 0x40046000c7c90974bf6737daca40208191f04204050003f20d05b83e802d04c1047045415800000014540003c3fc11c215

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1029c6a80a, 0x101b8a3214, 0x1011e2a80a, 0x11f162aa94,
   0x138bc15cf9, 0x11d9e23728, 0x15c4c8e2b5, 0x163d48e2b5,
   0x133aa47906, 0x1591f9543c, 0x1011d5c65a, 0x1009d5c65a]

def area1 : Nat := 0x4af2afbc8e6afba01f61929a2042aaeeaba0020505600bafb4582021c007009800500095ae02154a648800200004103401

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x101b8c7c7c, 0x125370ea5a, 0x146985c67c, 0x101d5478b8,
   0x10607c9520, 0x13200c7c7c, 0x208248f0eab5, 0x145031e25a,
   0x119015c65a, 0x1088351ab8, 0x10204c78b8, 0x100ba87c7c]

def area2 : Nat := 0xb7f0ff83080fe27a921c2fffcec0be8b0ffee324e302b0960

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1008f8eaf1, 0x1061c6a80a, 0x1021e2a80a, 0x10a466a80a,
   0x102534e2b5, 0x10338c9520, 0x103471c532, 0x1010f0eab5,
   0x1028f91ab8, 0x11bbf426b8, 0x13a40e5e21, 0x11d4b56014]

def area3 : Nat := 0x258295001008600082900804000021821202508832a18000d9ec6501060d741050413f0edc1410c243f100c4620180000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x11cb88eb3f, 0x1599c47cb8, 0x1390f1c720, 0x10238a3214,
   0x11c266388c, 0x201019d646b5, 0x11838dec7c, 0x13c5123614,
   0x102c66a80a, 0x10f28aaa0a, 0x10846d5c21, 0x1045563614]

def area4 : Nat := 0x35045390d928433188f5f37fcd200000ab32100df737dc000837d1fe12505fe023849254b41ae02704b4034800054b40fe

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x10c1d6545a, 0x133b5238b5, 0x1155515421, 0x111c66a80a,
   0x1140faa494, 0x1111c2aa94, 0x1088e15cf9, 0x149089e27c,
   0x1043a5ec7c, 0x155015c65a, 0x124844f85a, 0x10c236545a]

def area5 : Nat := 0xc945c23600cc2b2840c037084000308de390003c27794c0003de4b680100e680002063edbca68808ab6b2da210969b0401

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

def hubs6 : List Nat :=
  [0x18e8fea494, 0x10aca95c0a, 0x11a9de5e21, 0x11a1516014,
   0x139062545a, 0x1720c1ec7c, 0x13380e38b5, 0x10b256a80a,
   0x1164aa3214, 0x204019d646b5, 0x1102baaa0a, 0x12eabe0e0a]

def area6 : Nat := 0x2960060b9b25baa1aaaec0928c3abdb4842e1ba864524408486819415684492e53d9e41280003c7321800005df4000

theorem checked6 : Covered area6 :=
  Masks.Cover.packed hubs6 (by decide +kernel)

def hubs7 : List Nat :=
  [0x116cf5c65a, 0x114c8c7c7c, 0x108b3a5046, 0x11d3e44446,
   0x15b831e25a, 0x1043c23214, 0x1081e2a80a, 0x1233e5e014,
   0x11d250b021, 0x13d1440ab8, 0x102465180a, 0x1381c87821]

def area7 : Nat := 0x12d00bdd2648c7b3bf29ff2656350208290d3ff800300c0000db030c041096025d02083da49442da08502920e690000000

theorem checked7 : Covered area7 :=
  Masks.Cover.packed hubs7 (by decide +kernel)

def hubs8 : List Nat :=
  [0x11c0e5c414, 0x170390e20a]

def area8 : Nat := 0xa09a80250d60001041021a4bbc33c000410008402080000000000000000000000000000000000000000000000000000

theorem checked8 : Covered area8 :=
  Masks.Cover.packed hubs8 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : (((area0 ||| area1) ||| (area2 ||| area3)) ||| ((area4 ||| area5) ||| (area6 ||| (area7 ||| area8)))) = mask 392 := by decide +kernel
  exact covers ▸ (((checked0.join checked1).join (checked2.join checked3)).join ((checked4.join checked5).join (checked6.join (checked7.join checked8))))

end Seven.GateStar.Joint.F394

namespace Seven.GateStar.Bank

theorem r001143024 : AllLabels ⟨0,0,1⟩ ⟨1,4,3⟩ ⟨0,2,4⟩ :=
  Masks.labels Hubs001N.fits Hubs143F.fits Hubs024F.fits Hubs001N.sound Hubs143F.sound Hubs024F.sound Joint.F394.complete.read

end Seven.GateStar.Bank
