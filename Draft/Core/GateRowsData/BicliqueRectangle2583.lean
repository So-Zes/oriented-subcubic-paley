module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs035NSound
public import Draft.Core.GateRowsData.Hubs142FSound
public import Draft.Core.GateRowsData.Hubs343FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2583

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs343F.chart Hubs142F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x41923322769016, 0x82980646bd213a27, 0x91c18c18b0d27416, 0x618606b514de16,
   0x83c6cc0644067416, 0x91c90c8284067416, 0x4aad6899811016, 0x45910a31811016,
   0x53a6b9ab7cc027, 0x46c64535160416, 0x49d0f4f1ae9016, 0x5ad4f899394827]

def area0 : Nat := 0x2a837e9fb8fba6ffa7fe5fb87

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x520d430518de16, 0x4c8d3609ae9016, 0xb6868283693e7416, 0xb0d103027b4d3a27,
   0x43cd7811394827, 0x4d1465313d1016, 0x4c8328129a8a27, 0x89cc913535191016,
   0x828114c51b7cc027, 0x8442110a31811016, 0x88440c27ea21be2c, 0x4286fa2b5a022c]

def area1 : Nat := 0x14bad36b45951c34dbd2ef4fb

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x442d7811394827, 0x4886fa2b5a022c, 0x6645d6b458de16, 0x8819a5d6b458de16,
   0x528d6899811016, 0x4dec9a635a022c, 0x578d6899811016]

def area2 : Nat := 0x19c404014a446119c66319184

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : (area0 ||| (area1 ||| area2)) = mask 98 := by decide +kernel
  exact covers ▸ (checked0.join (checked1.join checked2))

end Seven.GateStar.Joint.F2583

namespace Seven.GateStar.Bank

theorem r035343142 : AllLabels ⟨0,3,5⟩ ⟨3,4,3⟩ ⟨1,4,2⟩ :=
  Masks.labels Hubs035N.fits Hubs343F.fits Hubs142F.fits Hubs035N.sound Hubs343F.sound Hubs142F.sound Joint.F2583.complete.read

end Seven.GateStar.Bank
