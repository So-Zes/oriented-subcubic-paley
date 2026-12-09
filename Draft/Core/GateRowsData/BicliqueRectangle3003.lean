module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs133NSound
public import Draft.Core.GateRowsData.Hubs335FSound
public import Draft.Core.GateRowsData.Hubs442FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3003

def table : Masks.Tables := Masks.Tables.stored Hubs133N.chart Hubs335F.chart Hubs442F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x46b18959c5543c, 0x5f8ca931c5543c, 0x5251895b55543c, 0x8c4ca9295b85503c,
   0x8d9c44c7c0eaa071, 0x8e4e88695b85543c, 0x961272595b55543c, 0x8d8f0d5a9a66323c,
   0x995e0538f4ad5471, 0x8c4e86995b55543c, 0x9d0e35055b2a323c, 0x8e9c318ab0d95471]

def area0 : Nat := 0x13c1be33f4755

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x931fe7465462a6aa, 0x8d892f85e0eaa071, 0x935b8f85e0eaa071, 0x4cd36432f47c05,
   0x804fd23395247c05, 0x4a1231fa195c03, 0x4e5231fa195c03, 0x58b156dd24ea03,
   0x80596b772428ea03, 0xab63c7465462a6aa, 0x8d9d92c91385503c, 0x9a48356931c5543c]

def area1 : Nat := 0x1f6401d82000002b41800f880

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x5332295b85543c, 0x402be1f468ea03, 0x473511f468ea03, 0x55cac395447c05,
   0x47b5156468ea03, 0x4e9568c385543c, 0x4e4ab8c385543c, 0x4e5551f468ea03,
   0x526e45b8f8ea03, 0x402e3a88f8ea03, 0x62b052fa195c03, 0x881c8fc3917d5c03]

def area2 : Nat := 0x32a3fe2ccafefff900e000003

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x408e3a88f8ea03, 0x805c9051fa195c03, 0x8e566538c1c6a43c, 0x5c75182a155c03,
   0x98874ad8c1c6a43c, 0x904c71ea8385543c, 0x87e645f57468ea03, 0x8007c3da8a255c03,
   0x4054b3aab1c606, 0x68c3f57468ea03, 0x805d4fd3f5555c03, 0x98cf52c91385543c]

def area3 : Nat := 0x3cc6035fe7e60d00bc00008

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0xa90748a7c385543c]

def area4 : Nat := 0xd00000000020

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) = mask 98 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

end Seven.GateStar.Joint.F3003

namespace Seven.GateStar.Bank

theorem r133335442 : AllLabels ⟨1,3,3⟩ ⟨3,3,5⟩ ⟨4,4,2⟩ :=
  Masks.labels Hubs133N.fits Hubs335F.fits Hubs442F.fits Hubs133N.sound Hubs335F.sound Hubs442F.sound Joint.F3003.complete.read

end Seven.GateStar.Bank
