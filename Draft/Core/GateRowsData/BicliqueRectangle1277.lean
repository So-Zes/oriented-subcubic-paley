module

public import Draft.Core.GateRowsData.BicliqueWidths
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs051FSound
public import Draft.Core.GateRowsData.Hubs203FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1277

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs203F.chart Hubs051F.chart
abbrev Covered := Masks.Cover ⟨28,49,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1238a84c07, 0x18a3ac380e, 0xc05d61c, 0x19d1e4aa38,
   0xd3de4b2, 0x1962380e03, 0x167a008035, 0xc218079,
   0xcce1e55, 0xd211c0e, 0x179258803e, 0xc597279]

def area0 : Nat := 0xfdfff7affffbfffffbffffffff7fffebffffefff1afffdf3e7dfbdfefdfbffefdfff76fdffffebdffffe7d9b76fdd1b66d7dffffefffffbf7c69dbf7cdb468dfa376ed3fbfeedd5fefdf5eaf1afd79924dbb7405d3a6d97bffdf9f6f4ebdfff7ebb7a75efbdbf5dbff6f5ff9f7edefcfbf7ffdf3ffdbdffefdfb7ffdef9dfffcbfdeb769d7f855fb71ee5fbe6ff5adbbefdf95935273ddf7d2feef3c2d4fe5efcfbf7bfce3f4c3d7ae5cb97

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x14711c3807, 0xcb0d655, 0x1a0afcaa0d, 0x1a6c90f238,
   0x179274aa47, 0xa908e07, 0xcea4855, 0xae51c15,
   0xb752c40, 0x17f91c461c, 0x1922dcf225, 0x1679e49a4c]

def area1 : Nat := 0xebd5af96be3cf568c5cb1f1e7a7569c1ac0a1f5a39fae7cf9e9d5a706bc2874eaf3a35e163ab473f58f8f3d3ab4e0d7850ebd5e756bc2c7068e7eb1f1e781062e48d8f295a38eac385812000e813a7465ca57ca571a7cd9e66ecda93d7cf47f65a01faf7dff73eacfdfbc55f9f127eb4f77ccfab1f5cf77ee7f49e1d3d76e1cac7d69effb9f563aa4e4cd87281c3a7aedc3958fbe7abfb2f04817ae3eb9e067c90e66ccda91d7cf47f65a01

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xb3d0e5c, 0x153a381c07, 0x1921e4aa0d, 0x1502008e34,
   0x18a3ac560e, 0x18b274f236, 0x187a74aa3c, 0x196404aa01,
   0x19ca382a07, 0x18b2588e09, 0x1759387c0e, 0xd21d60e]

def area2 : Nat := 0xeffd75f7cffff7fabab8c3fbffb077ffb7ea59bf3fffdbf7cfe8875e6cf9b3ffcaaf4e3fbfbff5d7ff3feffc0a6be00107dff9dffedfbe7664d7bf0e1d9ffe5479f3e7c5bf0a9d38eedee8d55f6cf99fdead7ef8eb54c18a0000181062e500000ec9011000000560800000000000026c143133fdafbf7a3cd9f3e6db851e6cf9f3288889002f0db6e157bb3e64c912224c093239f2d0c4cf9604d8286265cb1b221479b3e6460c500000c08

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x18933cf205, 0x1962005e0a, 0x199b75640c, 0x1a0a381c0d,
   0x16b1383407, 0x19991c3e0e, 0x1359808e0e, 0x19d1e4aa33,
   0x1a0afcaa4d, 0x1922e4f253, 0x169200d655, 0xd20d60e]

def area3 : Nat := 0x32687bb5e3ca8756dcd173ec000000000000a3d5a952bc7a51ead4a95e0d000000000000008900e4428c202440852a00800000000000029776dc8973ec0c9a3eedf9f2000000000060000000800a0028f56a14ab069fba376d2eb041810000900002e088c14b070356af7eadcaf4000002002800bddbe7fd5fbb0c08818e8e3c0000000000181ab578f56ad7a950a47a156a154e8d1aa0e9d0604000240180b8223252e9005c1118296080

theorem checked3 : Covered area3 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0xce90055, 0xc598079, 0x167a90f206, 0x1792901607,
   0x16a9381c07, 0x16ea902e07, 0x19ca383207, 0x19d1e4aa0c,
   0x1a3bac1c0d, 0x187a74aa0d, 0x175190380e, 0x1a0c8caa11]

def area4 : Nat := 0x1f8510885353ffca9ff97dbdd7a544a81a148ff4a773f12b07aa52285885a07801c892985fbe545983edeefd6a65c1d0b41f85399a015a3f429cc900ad03800e4480421970a2c81b4e7df9516a0687237801dcbed8419c0040014c20df4a7cb1b6100e810240890037d2970c00841800000000021cf0a080002f00ca52e588803b758993074040101030600000d60000100210c7850400017067c2872c44380228489022000ce083830a61

theorem checked4 : Covered area4 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x15011c741c, 0x15c91c781c, 0x1a42748e33, 0x19d1e4aa34,
   0x1a4a908e35, 0x1791ac8038, 0x14b1bcd240]

def area5 : Nat := 0xab640793387880408704143a1a8069d40448004c807220021eb85af52397880000000000002b942e44204201021c1050e86a01a7501120053201c880085a0069d004480010214001000000000000000013201c880084000000000000000000000000e851a74a11280000000000003a144182844a0000000000000e851060a112874288305089400000000000000000000000006801a74011207428830508940000000000000000000000000

theorem checked5 : Covered area5 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs5 (by decide +kernel)

theorem complete : Covered (mask 1372) := by
  have covers : ((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5))) = mask 1372 := by decide +kernel
  exact covers ▸ ((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5)))

end Seven.GateStar.Joint.F1277

namespace Seven.GateStar.Bank

theorem r011203051 : AllLabels ⟨0,1,1⟩ ⟨2,0,3⟩ ⟨0,5,1⟩ :=
  Masks.labels Hubs011N.fits Hubs203F.fits Hubs051F.fits Hubs011N.sound Hubs203F.sound Hubs051F.sound Joint.F1277.complete.read

end Seven.GateStar.Bank
