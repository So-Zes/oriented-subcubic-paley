module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs201FSound
public import Draft.Core.GateRowsData.Hubs410FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1890

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs410F.chart Hubs201F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xcda2a9b, 0x19b1c4501e, 0xc54c218, 0xc35886a,
   0xcd9b828, 0x19b30c6201, 0x18c9807018, 0x16a1a86008,
   0x18aab4c433, 0x1a7270300a, 0x19c434600b, 0x16a10c6218]

def area0 : Nat := 0xfffeffadfffbfefedfffffbdfffffffffffffffffedfffffeee9efdbdff7bdfffdffd7d207fffdf7efefffdfff75fffbfe

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x16a1445008, 0x1a31d8300a, 0x17eb94600d, 0x1451847018,
   0x1a72a07c18, 0x1a726cc431, 0x1a326c300a, 0x17eb0c500b,
   0x18aa8c500f, 0x1541445004, 0x1a81a83008, 0x17eb94600a]

def area1 : Nat := 0x6b1afdfffffbcde734db4d472dfdefbf9cdffdefdfff76bcffff6d257fdff75f7bcef400035efffdff6db7f6f65fdf7ffd

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x17eb48600b, 0x1518ec500d, 0x19b228300f, 0x18a8e06218,
   0x19b3107628, 0x171228c238, 0x16e228783b, 0x16e1c4c24c]

def area2 : Nat := 0x4691dd016905b456900000001de416d25ac52916f457d01b46a97fff4946358c424298fdfbd7d0d63b3f6092f7a7df4bd2

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : (area0 ||| (area1 ||| area2)) = mask 392 := by decide +kernel
  exact covers ▸ (checked0.join (checked1.join checked2))

end Seven.GateStar.Joint.F1890

namespace Seven.GateStar.Bank

theorem r013410201 : AllLabels ⟨0,1,3⟩ ⟨4,1,0⟩ ⟨2,0,1⟩ :=
  Masks.labels Hubs013N.fits Hubs410F.fits Hubs201F.fits Hubs013N.sound Hubs410F.sound Hubs201F.sound Joint.F1890.complete.read

end Seven.GateStar.Bank
