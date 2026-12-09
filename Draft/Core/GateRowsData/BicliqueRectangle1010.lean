module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs134FSound
public import Draft.Core.GateRowsData.Hubs543FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1010

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs134F.chart Hubs543F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd58e439, 0xb915639, 0xc75c872, 0xd5a3aab,
   0xc747200, 0x18e8e42008, 0xaace400, 0xd31c810,
   0xbb12449, 0xd59c800, 0xc407220, 0x1559c85c20]

def area0 : Nat := 0xfff7fdbffffffffffffffffff7ffeffffffffffffffff7fffffffffffffffffffffffffffbffffffffffffffffffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xb08e408, 0x17228c7224, 0xc755672, 0xcba0ab3,
   0x1ab3902c08]

def area1 : Nat := 0x869cfbf3f7ede6b7af9c7dfeedbff39ed6b00036db1efc9f696de19ea7719f696bf9d2d6e619f0003def00030da96f09f6

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : (area0 ||| area1) = mask 392 := by decide +kernel
  exact covers ▸ (checked0.join checked1)

end Seven.GateStar.Joint.F1010

namespace Seven.GateStar.Bank

theorem r004134543 : AllLabels ⟨0,0,4⟩ ⟨1,3,4⟩ ⟨5,4,3⟩ :=
  Masks.labels Hubs004N.fits Hubs134F.fits Hubs543F.fits Hubs004N.sound Hubs134F.sound Hubs543F.sound Joint.F1010.complete.read

end Seven.GateStar.Bank
