module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs044FSound
public import Draft.Core.GateRowsData.Hubs534FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1695

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs044F.chart Hubs534F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xbd0f459, 0x14a9b8c408, 0x1aac156613, 0x19746d661f,
   0x16ab109410, 0x197415e80f, 0x1aa3b04010, 0x17ab509205,
   0x1a34156054, 0x17aa486220, 0x197bf56677, 0x1929183e13]

def area0 : Nat := 0xe5fff5fe53bff7d94fdbd16f3ed3f7ff7fff6ffdffe53bf5f9af9fdf7fbb5f7fffbffefffdffefffb7ffbffbffffffd7df

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x17624c7e08, 0x32e519f07013, 0x1869d07408, 0x18c924400c,
   0x197414f417, 0x1929e82c0b, 0x1761442810, 0x18d1648c18,
   0x1973d0b22d, 0x1491241001, 0x149a48a203, 0x1632486208]

def area1 : Nat := 0x9a6fffff38ff7b0f69364cfbffdff78c37849637e7fbaf6f9e43709cbbfc8026964154a24aa4831c4a9ae97799cb28e907

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1871889208, 0x176230920a, 0x197365760d, 0x15da40600f,
   0x19f414b613, 0x1933b09219, 0x19f1643c1b, 0x192acd0a1f,
   0x17624d2425, 0x17aa48922b]

def area2 : Nat := 0xc9ff00da9e8451bdf996e2082f7ea9eae72e5bb10ca9ea00039ae96d052137920a036d0058d690db527129a216d30acb7e

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : (area0 ||| (area1 ||| area2)) = mask 392 := by decide +kernel
  exact covers ▸ (checked0.join (checked1.join checked2))

end Seven.GateStar.Joint.F1695

namespace Seven.GateStar.Bank

theorem r013044534 : AllLabels ⟨0,1,3⟩ ⟨0,4,4⟩ ⟨5,3,4⟩ :=
  Masks.labels Hubs013N.fits Hubs044F.fits Hubs534F.fits Hubs013N.sound Hubs044F.sound Hubs534F.sound Joint.F1695.complete.read

end Seven.GateStar.Bank
