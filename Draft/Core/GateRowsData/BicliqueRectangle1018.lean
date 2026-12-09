module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs012FSound
public import Draft.Core.GateRowsData.Hubs143FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1018

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs143F.chart Hubs012F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x11a0f5ccab, 0xb90e639, 0x10d80ea2e4, 0x10d80e3439,
   0x1130155872, 0xa21c200, 0xaac7400, 0x101c78e639,
   0x980e800, 0x1009d15a39, 0x101ab5cc72, 0xb063439]

def area0 : Nat := 0xc677adfebefce5b6e5c75fffeafbe1b6dfd56f5e7ecdee08dfbf7c4ef1bfd65fbef77dffffc6fd5f7d67dafea5adcf600c

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x100ab4ec00, 0x100d4dca00, 0x1014787600, 0x105810e639,
   0x130008e839, 0x107805cc72, 0x100b9a3439, 0x11e8d1cc72,
   0x11e324e639, 0x104005cc72, 0xb915639, 0x1351d9c200]

def area1 : Nat := 0xd83769ed8af4e69ac76f5d3bf69bdbff465d0c66dad02769eb8bbfbafcbf6eebace6fdffbff9bdbffe6d908e7fae4be29e

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x150b947400, 0x11f0ece800, 0x1189be30ab, 0xc755872,
   0x10b8123c39, 0xd295872, 0x1028055a72, 0x10154dc839,
   0x124b96a672, 0x101ab4ec00, 0xd58e439, 0xc755672]

def area2 : Nat := 0xeff5bdeef3ddf7aeaffdbe7f239fef3f9ef7bfd659c6f59f6e6f79ffe73fdf7e6affdfe7f399fff7f9ff77fd65de7f79f7

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1040d1cc72, 0x104015cc72, 0x1021d5c839, 0x101c7808ab,
   0x8b1caab, 0xa69cc72, 0x1013955672, 0x117479c8ab,
   0x10b806a672]

def area3 : Nat := 0xdcddf7dfdfd7fdfdd57f1ffef71f5f56a6171c43f8fdf4000c4d97d75fdd7d5dcd57d0ffcf79f5f5624151c43f06f91450

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| area3)) = mask 392 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join checked3))

end Seven.GateStar.Joint.F1018

namespace Seven.GateStar.Bank

theorem r004143012 : AllLabels ⟨0,0,4⟩ ⟨1,4,3⟩ ⟨0,1,2⟩ :=
  Masks.labels Hubs004N.fits Hubs143F.fits Hubs012F.fits Hubs004N.sound Hubs143F.sound Hubs012F.sound Joint.F1018.complete.read

end Seven.GateStar.Bank
