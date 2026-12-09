module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs140FSound
public import Draft.Core.GateRowsData.Hubs432FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F367

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs140F.chart Hubs432F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xaa5cc3c, 0xaa8ec03, 0xd51ca06, 0xc647605,
   0x11c9c95a03, 0x119468ec03, 0x11b2b0ec03, 0xaa87605,
   0x10755a3638, 0x103b85543c, 0x12a2a5c675, 0x11955a3638]

def area0 : Nat := 0x1efbadee537bffebbd7f52fb3adecffff7f0a62eff5dfc31a9cffa5ee537dffb8af7fdfffd846cfffd7f98a6eff5dfc000

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x119470ea3e, 0x1071cd5c3c, 0x11239aa871, 0xab4ec03,
   0x15fab07203, 0x1008f5c406, 0x10d1cd543c, 0x11cd5a3638,
   0xd50ec03, 0x1000e8ec03, 0x1012b87605, 0x10baac7805]

def area1 : Nat := 0x96d6efbeffdfffbeec6f4fdfeebb7ffffffdfcfcdc16d6ebb96d6c7bedfdfffbccdb7cedfbeff7df7bffddcf84c96d6c23

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xb8ce83e, 0xb84ea3e, 0x16e9cdcc3c, 0x1009caa803,
   0x1005423203, 0x100b995a03, 0x1009d5c406, 0x1001cd5405,
   0x10138c7805, 0x1192b1c606, 0xd40e203, 0x10d1cd5405]

def area2 : Nat := 0xf2ff5dfd0bd15df1cdf7d2db357ff5fd97cf1dcf79308b45df98d976d7bf35dfbdd7d527d3dffdf7c978e294110b088000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x119544ea3e, 0x1002a0e203, 0x131470ec03, 0x120469c675,
   0x1192b1c63e, 0x10d558e203, 0x10bb90ea3e, 0x11cd44ea3e,
   0x1070f63206]

def area3 : Nat := 0xa1fa09e8024c22b08e87a94f600be1ced33b1fe00c9084000c987cff808614b110585b04c2443a5ac13040240000083fff

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| area3)) = mask 392 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join checked3))

end Seven.GateStar.Joint.F367

namespace Seven.GateStar.Bank

theorem r001140432 : AllLabels ⟨0,0,1⟩ ⟨1,4,0⟩ ⟨4,3,2⟩ :=
  Masks.labels Hubs001N.fits Hubs140F.fits Hubs432F.fits Hubs001N.sound Hubs140F.sound Hubs432F.sound Joint.F367.complete.read

end Seven.GateStar.Bank
