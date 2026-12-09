module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs014NSound
public import Draft.Core.GateRowsData.Hubs043FSound
public import Draft.Core.GateRowsData.Hubs534FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1957

def table : Masks.Tables := Masks.Tables.stored Hubs014N.chart Hubs043F.chart Hubs534F.chart
abbrev Covered := Masks.Cover ⟨28,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xbd0f459, 0xbb12449, 0x1972ccf40b, 0x197415e80f,
   0x182accb21e, 0x14a9b8c408, 0x17aa486220, 0x1761886a10,
   0x16a2ed1449, 0x197365760d, 0x192acd0a1f, 0x17ab509205]

def area0 : Nat := 0xf5fd00afffd43a6ffffff2fa3fffffffffaffffffafffffffbffbffeeb7fffe9efedffffffffffffe7bfbfffdffeb7ffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x14da484019, 0x18aa448c08, 0x151988b008, 0x1aa3b02003,
   0x192aec2608, 0x19f1643610, 0x1929183e13, 0xc949220,
   0x1741244001, 0x19b3b03208, 0x19b2089808, 0x17a26c5210]

def area1 : Nat := 0xe39eeef1005aefc01c414fbffeff905fcf7e39c414bbbfeff4014401948400075a5359948752900012cf75a6779b585109

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x16ab109410, 0x17a1641001, 0x1762486202, 0x1762309204,
   0x1619888208, 0x149a288208, 0x1928e0400d, 0x197bd0b22c]

def area2 : Nat := 0x8de2138343e14d394c10c0002f7ffd7c35cb4fd94f0d7237c00000000001c41000080020000007105c4100008000000000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : (area0 ||| (area1 ||| area2)) = mask 392 := by decide +kernel
  exact covers ▸ (checked0.join (checked1.join checked2))

end Seven.GateStar.Joint.F1957

namespace Seven.GateStar.Bank

theorem r014043534 : AllLabels ⟨0,1,4⟩ ⟨0,4,3⟩ ⟨5,3,4⟩ :=
  Masks.labels Hubs014N.fits Hubs043F.fits Hubs534F.fits Hubs014N.sound Hubs043F.sound Hubs534F.sound Joint.F1957.complete.read

end Seven.GateStar.Bank
