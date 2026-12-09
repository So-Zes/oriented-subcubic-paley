module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs102FSound
public import Draft.Core.GateRowsData.Hubs410FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1888

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs410F.chart Hubs102F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x11c2ce3c3b, 0x118a49503a, 0x109d1a3c3b, 0x106b96a03b,
   0x10a545ca73, 0x1052b0ec3d, 0xab4ec01, 0x1088e95a01,
   0x1098f2a602, 0xd42343b, 0x107aa0ec3d, 0x1080c1503a]

def area0 : Nat := 0xbecde7cfef4824edb45b016d1db4def7fff2ec0c30bef3e75ce77886ff74504c434000c631e973fd37fd4a76fcffefcb04

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x10526e3073, 0x107aaaa03d, 0x1051c23c3b, 0x107b815a76,
   0x10f8a2a074, 0x105231cc3b, 0x105465cca8, 0x107b963076,
   0x1142b23073, 0x1059daa03b, 0x11c2a1cc3b, 0x1232ce3c3b]

def area1 : Nat := 0xa2a3db0a029da0000e630000fd8a6ca9ea382ceda0902109dfbcaf87fdcdf2afd5ffd5f93fffbedf9eeadb5fff5dd4364

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x119b8cec01, 0x1263963073, 0x1399c23c3b, 0x109ac2303b,
   0xd4634ac, 0x10a30c7604, 0x1189615a01, 0x13f3c55a01,
   0x10445ea03a, 0x11f9f23c01, 0x105c56a03d, 0x1041da303b]

def area2 : Nat := 0x9efaebaeffffff77d842400016f7eeffdfeb2f2ef8eb6f7ba5924000ffac1187ad7105fb6dcc7ace50457fb7edbd927f9f

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x11fbb2a074, 0x11d9995a3a, 0x10bb963073, 0x101d38ec01,
   0x1031c63c04, 0x107cd9cca8, 0x1010ee3c01, 0x1109d2a602,
   0x1021d95a02, 0x1371c23c3b, 0x105c60ec3d, 0x106ab1cc3b]

def area3 : Nat := 0xdefbedbfef659e0003bdafffd5bc8a7a19a271bfdffff7fbf89e4b60c925e41ad8c641c025b60bfaf9e90b63249d924b60

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0xb98e63d, 0x10c46dca76, 0x109ab0ec3b, 0x10a3955076,
   0xc79c202, 0x102c35ca02, 0x106a6e3073, 0x11f1c2a601]

def area4 : Nat := 0xcb1b00a8823fef020ac4300030cabdae7abeb1ac43db371ceabc975bd4276410002403ffa7149f98f7e1aa8bf7bf9c4b7a

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) = mask 392 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

end Seven.GateStar.Joint.F1888

namespace Seven.GateStar.Bank

theorem r013410102 : AllLabels ⟨0,1,3⟩ ⟨4,1,0⟩ ⟨1,0,2⟩ :=
  Masks.labels Hubs013N.fits Hubs410F.fits Hubs102F.fits Hubs013N.sound Hubs410F.sound Hubs102F.sound Joint.F1888.complete.read

end Seven.GateStar.Bank
