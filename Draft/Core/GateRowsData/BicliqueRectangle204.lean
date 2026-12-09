module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs054FSound
public import Draft.Core.GateRowsData.Hubs114FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F204

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs054F.chart Hubs114F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3558e2b95471, 0x3548db880c05, 0x333843888a28, 0x1719c47c04,
   0x3543c8f87828, 0x18e3895606, 0x18e2b8ea39, 0x1719d47802,
   0x3548b1c40c04, 0x3086e0f87a06, 0x3528dc655c3c, 0x346759c07c1c]

def area0 : Nat := 0x3ffe5bf1efef7f56fc7bf167d589afeeff95e6c0a11e6c6931f7d7ff17ecbfb725d7cb136dfff17a5ffd57fc5af532dffd47e85e946e419b166c5cb57e55ef06a97fb57e45ac16f914b7ffc7fa7fec7ee721cfef7f6cbff96fc7bfadec5bf0efc19f5626bfbbfe579b028479b1a4c7df5ffc5fb2fedc975f2c4db27b81e937f55ff06bd4cb27f51fa17a51b9066c59b172d5f957bc1aa5fed5f916b05be452cbee1fe89ea0fb8c873fbc9ca

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x355559c80a03, 0x1aa2a8e205, 0x2f26e2a4ea61, 0x3467d33d520c,
   0x1a938cea38, 0x18cb8cea06, 0x352773815c58, 0x1712dcce61,
   0x35571aa8aa2e, 0x3085920c7818, 0x3528e1c87c20, 0x1571c47805]

def area1 : Nat := 0x393c9b03a40ae920903621dc674f1bfe7be8dae5bf9bea75d110c8e41e707de1e7c30a1efdfde29a84126fac1080e28596d554124d25d4c55155166d6bef5d3ff25b56dbd7ff2db75bf5ff73f9f4d73ebcfb53eadffceef36d0e943bf68b61d8c7719f3c6fe9efa2fe12fe6fa9d34443239079c1f7879f0c287bf7b7ce5b3041eeb233cacf134ace7908e09713908d6a31e08fbffcffdb6dcf6f3ffcb69a6bd7fc4fe35154bac3e50fa17f7

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1aa465c403, 0x31c722a4ea08, 0x3558e2a87839, 0x35567a8c0a04,
   0x1aa474e206, 0x1aab8d5272, 0x18eb88e606, 0x35271aa47210]

def area2 : Nat := 0x12924b60440001021210682080048278094c27900c801108483b80a28aac0a802900a209809ec47b24ae96e29ae97b802182280b292660b800a208a0004dfc25b63ac37f4924b7d44a5b396eff1253cc4f3b2486d31c4a492d81100004084841a08200125be02530de56f2006c33e0ee029a7bf16f01a402883e427b11ec96ba5bcb6fa5ef069608a02ca49982e0028822800137f096d8eb0dfd2492df51296ce5bbfc494f313cec921b4c7

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,5,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,5,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F204

namespace Seven.GateStar.Bank

theorem r001054114 : AllLabels ⟨0,0,1⟩ ⟨0,5,4⟩ ⟨1,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs054F.fits Hubs114F.fits Hubs001N.sound Hubs054F.sound Hubs114F.sound true 2 Joint.F204.selected Joint.F204.complete

end Seven.GateStar.Bank
