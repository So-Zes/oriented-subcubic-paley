module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs005NSound
public import Draft.Core.GateRowsData.Hubs043FSound
public import Draft.Core.GateRowsData.Hubs534FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1063

def table : Masks.Tables := Masks.Tables.stored Hubs005N.chart Hubs043F.chart Hubs534F.chart
abbrev Covered := Masks.Cover ⟨7,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xbd0f459, 0x1928f41005, 0x19f3984006, 0x19746d6602,
   0x13d1642002, 0x182acc7408, 0x1aac156613, 0x17a1641001,
   0x18e330f403, 0x197415e80f, 0x182accb21e, 0x1929201002]

def area0 : Nat := 0x2d97ff5feeffeff779f6fffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x178acc8203, 0x1972cc7c1a, 0x1972eccc30, 0xcf90408,
   0x192aec1003, 0x17a2a48203, 0x15d9e84006, 0x15d9d09408,
   0x14a9e8a208, 0x192a54ae08, 0x182accb20d, 0x19e3d02610]

def area1 : Nat := 0x336f43d45be0342aded9b4040

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x19f3846e10]

def area2 : Nat := 0x802000000000000000000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : (area0 ||| (area1 ||| area2)) = mask 98 := by decide +kernel
  exact covers ▸ (checked0.join (checked1.join checked2))

end Seven.GateStar.Joint.F1063

namespace Seven.GateStar.Bank

theorem r005043534 : AllLabels ⟨0,0,5⟩ ⟨0,4,3⟩ ⟨5,3,4⟩ :=
  Masks.labels Hubs005N.fits Hubs043F.fits Hubs534F.fits Hubs005N.sound Hubs043F.sound Hubs534F.sound Joint.F1063.complete.read

end Seven.GateStar.Bank
