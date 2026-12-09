module

public import Draft.Core.GateRowsData.BicliqueWidths
public import Draft.Core.GateRowsData.Hubs014NSound
public import Draft.Core.GateRowsData.Hubs102FSound
public import Draft.Core.GateRowsData.Hubs230FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1981

def table : Masks.Tables := Masks.Tables.stored Hubs014N.chart Hubs230F.chart Hubs102F.chart
abbrev Covered := Masks.Cover ⟨28,49,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x135999ca3b, 0x11e1d9ca3a, 0x11a314ec3b, 0x1571fe383a,
   0x119d54ec01, 0x13346dca02, 0x1192b9ca01, 0x121a35503a,
   0x131a5e3c3b, 0x11e235503a, 0x11d9d2a03a, 0x11e3a6a074]

def area0 : Nat := 0x18d04286071f9c2e74f9f3e5e9848b1658f871c2548b4c3d7a01aedf963628c42757a10e9efbd9bf778fff7dfddfffcff7b6926edd63f3df4d77ffb1fdefbd9bb758fff7daddfffcff7bef66fdfe7ffdf7f77fff3fc02002004885200000000000000000000000000c2800010384000000000000034e8000046801a7400002340000000000000069d000089d2a100950e043800800801221480d3a000011a0000000000000000000000000

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1193863074, 0x119b955076, 0x18db84e83a, 0x13c550ec01,
   0x1389d1ca3a, 0x1260ecec01, 0x2644c9fe383a, 0x1198f9ca01,
   0x148b8cec01, 0x103d51503d, 0x103aa23c73, 0x107c62a2ac]

def area1 : Nat := 0x7840c883015c3f77ed41864e13b2af99837eefdcbddce917c40c2800200183f67efe38eff3fbbf6f9d7778fddffdce9bfc7ecffec70cbe3f67ee41824e1fb3f6f1c7778fd9fb90609387ecfffe71dffc3000c100020c5a80688421060000000000000600182040c18a500110a4400000000000000010206883a7496a01a2148c183000c100020c52840d95766800000000000006001820004183000c100020c5a8068852306

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xb98e63d, 0x1059cea03d, 0x1069cea03d, 0x103b9a3073,
   0x106aa1cc3d, 0xab4ec01, 0x1432b0ec01, 0x10739a3073,
   0x1122a63073, 0x1099c1cc3a, 0x1068e1c273, 0x105380e83d]

def area2 : Nat := 0x3fffefffffbf3c997224c2970ffffbffffefcffffd7f8d73a4000000000001f7ff7ffffdf9ffffbffffefcb20540030a483fffefffefbf2000000000000e0cb912614a87265c8930a5c0078e0e0438f122100d529d50ffffaff9ae7cecc99124c4001effebfe7bbf3f7ef57b35ce913060a112874fdffd7fcf77e7fffebfe6b9f2f7ff5ff3ddf97bf7abd1ae7c89830508963e65dba3ec4b1f3ffff5ff3ddf9

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x107545cca8, 0x10e46aa03d, 0x109c7aa03a, 0x10acbd5076,
   0x109ac2303b, 0xc61c273, 0xd42343b, 0x101aa0ec01,
   0x109d0e303b, 0x1088323073, 0x10f832a074, 0x135ab1cc3a]

def area3 : Nat := 0x2250e913060a7328f4898b15bfceeb7bf5b96000000000000f7eb9fab56e5fbfd7fdda3450000000000001ebf77f5efde3ffebbfefd6e5f200c0800810bddefb6ed5bbfcca3d2262c56e401810010217b7cfdc98b15ae943b46e1c29afc71b5ca1fbfffbedffd7ffbe599567d528f77eadeaf1e01eff7df7eddb740830a0c2850dfbd76ddebf77ffefbfffbb6ec5a7d63e5cb5fffaffbbc78a7bf9e7d73f7ffffcfb7ff5ffe58a3c0890c06

theorem checked3 : Covered area3 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x107aaaa03d, 0x13ab9aa03d, 0x11e469c273, 0x105c65cca8,
   0x12339a3073, 0x124544e83d, 0x1269cea03d, 0x11f3a6a074,
   0x129aaaa03d, 0x107c79c2a8, 0x105395503a, 0x105c1ea03d]

def area4 : Nat := 0x89912604993228400548000027e56b956f4c9a9001da02204b3660e998634edcbd74ede9b400000000000177ef5d3b7e6dd6840ed1110228400548000026e5eb876fddaa100152000008991260499326a4007680881081d72e0499532e0c18b366cd96848e51350209da65c8d2022cddb3e6618d377ee5d3b3e6d012348012264dbf3476cdbbb66e56981664c977efdf3b7e6df3f7cf99a674dbf3476c9bbb65edf3f46dd9b67cd1d334c69

theorem checked4 : Covered area4 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x106cbdcca8, 0x105d41ca02, 0x10acbd5a76, 0x110832a074,
   0xd4634ac, 0x11949d5a76, 0x1010ee3c01, 0x105086a074,
   0x1052b5cc3a, 0x103ac23c3b, 0x12dc6aa03d, 0x142ab23073]

def area5 : Nat := 0x3850a040051c28422143813ef4e193a3d88e5f3a74e8c9a50e8d383060d6cfdebc787168000000000001f3f7afdf9e5e7af9d7c7874f3c7c6bf1e387be7ef5bbb3c9c000000000000627950a444453d3efe7b73e7c897ba5e7db2ecd3f56f1f99764ddfb27ce8ab36ef528f765de3eb5eef5d3fdbbffe7fbdd5eb9fae5cecebb76ff7bdffe5fbf7ffdfffbafffffffffffd772fefbfbf6cfb16ffcbffb65d8b7fe5ffdb2e44bdd2f3ed97

theorem checked5 : Covered area5 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs5 (by decide +kernel)

def hubs6 : List Nat :=
  [0x103aa1cc3b, 0x10aa35503a, 0x105d4234ac, 0x10592a3076,
   0x1071d2a03b, 0x1020e95a01, 0x101396a601, 0x105ab2343b,
   0x105479c273, 0x11d1c2a601, 0x101950ec01, 0x10f2a1cc3b]

def area6 : Nat := 0xfcbb16669bb978f5e3f76c1ebf6ec5bbe6ee4024083100018fd33c5ed923c24686183440e0000000000001fb77afdd377addfad7ef9bbd7091e0c408163f6ed5fbe6ef499d1a6cd173ae9b3478a193c7efdebf76dde901230dbb007402518354801a952204a912005044c3912c1c924c1173200f0912000091020952285eb92086e9d62f7e91eba244181a60e091310add90724898816ec819000000000000355ab1fbf4874001102448012

theorem checked6 : Covered area6 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs6 (by decide +kernel)

def hubs7 : List Nat :=
  [0x11703d5a3a, 0x105086a274, 0xd4dca02]

def area7 : Nat := 0xca850e4cb91000000000000032a143932e440000000000000000000000000654287265c880000000000001950a1c997221ce9d0e5cf99000000000000032a143932e441950a1c997220000000000000654287265c88000000000000000000000000000000000000740183000890041a642043824000000000000f86b96811f290000000000003a00c1800448020d321021c12106990810e097401830008900000000000000000000000000

theorem checked7 : Covered area7 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs7 (by decide +kernel)

theorem complete : Covered (mask 1372) := by
  have covers : (((area0 ||| area1) ||| (area2 ||| area3)) ||| ((area4 ||| area5) ||| (area6 ||| area7))) = mask 1372 := by decide +kernel
  exact covers ▸ (((checked0.join checked1).join (checked2.join checked3)).join ((checked4.join checked5).join (checked6.join checked7)))

end Seven.GateStar.Joint.F1981

namespace Seven.GateStar.Bank

theorem r014230102 : AllLabels ⟨0,1,4⟩ ⟨2,3,0⟩ ⟨1,0,2⟩ :=
  Masks.labels Hubs014N.fits Hubs230F.fits Hubs102F.fits Hubs014N.sound Hubs230F.sound Hubs102F.sound Joint.F1981.complete.read

end Seven.GateStar.Bank
