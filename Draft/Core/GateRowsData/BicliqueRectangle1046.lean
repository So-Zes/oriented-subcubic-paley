module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs344FSound
public import Draft.Core.GateRowsData.Hubs423FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1046

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs344F.chart Hubs423F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1019c9e432, 0x1059ae1e32, 0xd58809d, 0x107d59564e,
   0x100b5a4832, 0x1012e64832, 0x10a0e55664, 0x1024357264,
   0x10bc76ac6b, 0x1042ade44e, 0x10f1e5e44e, 0xb75005c]

def area0 : Nat := 0xf7ffeffdbffcbfdfffefffffd9c7fafffffeffffffffff9df00000004a7d29ed39f4c3fbff0cbdb7dade7bfc0007bfc29b

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x11fc210e15, 0x11cac9ba2a, 0x118cccb823, 0x1014517264,
   0x11c89a1e32, 0x101a188015, 0x131ac87215, 0x118c215623,
   0xce9005c, 0xb74809d, 0x100ce64832, 0x1013ae4832]

def area1 : Nat := 0xa72e2bbaffdff00039cf00000009aff94d822ff6fb8ac6bdeffd8cffefc000e9ffffffbffadfeeffaffffffffffffc96e

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1053923a32, 0x1053598064, 0x1033ae4832, 0x103d587223,
   0x118ac8e415, 0x1011e5804e, 0x1023ca9e6b, 0x133ac87215,
   0x10339282c0, 0x103d590e15, 0x103aadc82a, 0x11bc210023]

def area2 : Nat := 0x8a7e3da5ffe79fffffedf00037ffdb7ebfafb7e60b9ffe6dfedffb7f79fdf7fd4bf92dfdff35d7dffd2ffdfff7dfdfff7f

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x10e2adc82a, 0x101b9282c0, 0x101475ba2a, 0x118c207223,
   0x1784cce415]

def area3 : Nat := 0x2920000000443539f000110d4e7c1084e7c000000029230b3f7fb0eec2fddfc000fdff77fb0bf77f0003f77f4fff7f

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| area3)) = mask 392 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join checked3))

end Seven.GateStar.Joint.F1046

namespace Seven.GateStar.Bank

theorem r004344423 : AllLabels ⟨0,0,4⟩ ⟨3,4,4⟩ ⟨4,2,3⟩ :=
  Masks.labels Hubs004N.fits Hubs344F.fits Hubs423F.fits Hubs004N.sound Hubs344F.sound Hubs423F.sound Joint.F1046.complete.read

end Seven.GateStar.Bank
