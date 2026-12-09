module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs014NSound
public import Draft.Core.GateRowsData.Hubs034FSound
public import Draft.Core.GateRowsData.Hubs543FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1947

def table : Masks.Tables := Masks.Tables.stored Hubs014N.chart Hubs034F.chart Hubs543F.chart
abbrev Covered := Masks.Cover ⟨28,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xbd0f459, 0xbb12449, 0x16a188b008, 0x18a1889208,
   0x1a32ec9a08, 0x17a1e83815, 0x1972ed2230, 0x19f2cc3610,
   0xcba0ab3, 0x1490d01a08, 0x192924500a, 0x1933b06c08]

def area0 : Nat := 0xf19fc67fffdc65fffcbff6fb3ffffffffeffffffeeffbbfef93dd3bf2b7cade93ddbff06fc1bf2b7eefffffd3bf06fdbff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1761243010, 0x192a8c8c20, 0x1972ed2411, 0x17a2ec2808,
   0x16a2482c08, 0x1929e8b20a, 0x1971e8460e, 0x1761444410,
   0x1599642e07, 0x1a43b02610, 0x17a9246210, 0x1a13b0921c]

def area1 : Nat := 0x8fe21aa96f05ba00027fc06ea5bc96fa5ba9ffa3fa86e27fac970000d6734712d215512502f68c4335712501451f77367c

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x192a6d0c49, 0x19b2086c08, 0x182accb20c, 0x19f3c82e10,
   0x149a486e16, 0x1762ccba17, 0xcf9d810, 0x1522481a08,
   0x18a9242008, 0x182aec3008, 0x182aec4e08, 0x149a086c08]

def area2 : Nat := 0x92962a04a182005a1c00092972a64a1a6a5da9c2009a962a037b986104b018c4218522508552316b94a6358986116b018c

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1619888208, 0x149a288208, 0x1929e8400a, 0x19f2cc2c10,
   0x17a26c3810, 0x17a24c6610, 0x1931246a10, 0x1809244011,
   0x1973b0f413]

def area3 : Nat := 0xc0030505604580034350003435f1dc030d0d587700c00300a734190a70000000220888220080a7020800034198a7029c

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| area3)) = mask 392 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join checked3))

end Seven.GateStar.Joint.F1947

namespace Seven.GateStar.Bank

theorem r014034543 : AllLabels ⟨0,1,4⟩ ⟨0,3,4⟩ ⟨5,4,3⟩ :=
  Masks.labels Hubs014N.fits Hubs034F.fits Hubs543F.fits Hubs014N.sound Hubs034F.sound Hubs543F.sound Joint.F1947.complete.read

end Seven.GateStar.Bank
