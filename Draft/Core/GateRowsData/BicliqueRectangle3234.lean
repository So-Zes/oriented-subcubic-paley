module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs233NSound
public import Draft.Core.GateRowsData.Hubs334FSound
public import Draft.Core.GateRowsData.Hubs351FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3234

def table : Masks.Tables := Masks.Tables.stored Hubs233N.chart Hubs334F.chart Hubs351F.chart
abbrev Covered := Masks.Cover ⟨7,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a9b942e07, 0x1569d8480c, 0x18f0ec5c14, 0x18f1405819,
   0x1569bc5627, 0x2a649144a032, 0x18b8f45c03, 0x19baccc217,
   0x16fb08bc24, 0x172b054234, 0x1a9b5c1002, 0x19bb982e05]

def area0 : Nat := 0x3afb7ffdeff8c75bff86f6299

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x19b8d82e10, 0x18d1cc6c16, 0x14f9cc4806, 0x13b0ec5c10,
   0x18fb5cf624, 0x18bbf06c2e, 0x188299102e, 0x1a4ab4de31,
   0x172b0d4234, 0x1a12b0de56, 0x186394f66f, 0x1a8bf1ae7b]

def area1 : Nat := 0x1d6ba00e241f39e401398ddef

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x16ba20ba00, 0x1a61804217, 0x19bb295e17]

def area2 : Nat := 0x4441410000111014004000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : (area0 ||| (area1 ||| area2)) = mask 98 := by decide +kernel
  exact covers ▸ (checked0.join (checked1.join checked2))

end Seven.GateStar.Joint.F3234

namespace Seven.GateStar.Bank

theorem r233334351 : AllLabels ⟨2,3,3⟩ ⟨3,3,4⟩ ⟨3,5,1⟩ :=
  Masks.labels Hubs233N.fits Hubs334F.fits Hubs351F.fits Hubs233N.sound Hubs334F.sound Hubs351F.sound Joint.F3234.complete.read

end Seven.GateStar.Bank
