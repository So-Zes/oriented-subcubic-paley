module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs023NSound
public import Draft.Core.GateRowsData.Hubs034FSound
public import Draft.Core.GateRowsData.Hubs534FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2152

def table : Masks.Tables := Masks.Tables.stored Hubs023N.chart Hubs034F.chart Hubs534F.chart
abbrev Covered := Masks.Cover ⟨7,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x19f1886208, 0x16a2ed1449, 0x1929886a20, 0x1a03702410,
   0x15d9506220, 0x17f9888208, 0x1411143008, 0x1943b11a08,
   0x15da483011, 0x19f3306220, 0x192ad9040c, 0x1761442810]

def area0 : Nat := 0x3fefefff9ffdfffefffffef6b

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x17630c8212, 0x192aec1808, 0x19b3b02808, 0x1411145e08,
   0x192a4d1e0a, 0x192924500c, 0x18a9242c10, 0x19f47c8211,
   0x1929243a12]

def area1 : Nat := 0x20981105f693184f690001bfd

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : (area0 ||| area1) = mask 98 := by decide +kernel
  exact covers ▸ (checked0.join checked1)

end Seven.GateStar.Joint.F2152

namespace Seven.GateStar.Bank

theorem r023034534 : AllLabels ⟨0,2,3⟩ ⟨0,3,4⟩ ⟨5,3,4⟩ :=
  Masks.labels Hubs023N.fits Hubs034F.fits Hubs534F.fits Hubs023N.sound Hubs034F.sound Hubs534F.sound Joint.F2152.complete.read

end Seven.GateStar.Bank
