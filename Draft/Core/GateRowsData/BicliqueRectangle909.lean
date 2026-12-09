module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs011FSound
public import Draft.Core.GateRowsData.Hubs510FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F909

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs011F.chart Hubs510F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1ab1c8a200, 0xcf9c8a3, 0x155a28c239, 0x1a74813608,
   0x2d5562806a03, 0x1722ac622a, 0x19b4558605, 0xcba3a51,
   0x1a74553603, 0x19b4353606, 0x19f30c7220, 0x16e2a0e431]

def area0 : Nat := 0xfdbff6ffffff7fffdffffbfffff7ffeefb3ff7ffddff2ff6fffffff7ffffffffffffffffdff5ffffffb7bdafff7fffbfdd

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1a34754639, 0x19f4754602, 0x19c98cb629, 0x16430c6820,
   0xc14d451, 0x16a2486201, 0x1ab26c8214, 0x17ca147a1a,
   0x1762aca238, 0x155a28c201, 0x1a73e53603, 0x19f4754608]

def area1 : Nat := 0xdb6f7f73fb3ef7ffedb4cfbfffdfb08feffafe3fe7dbdf4d1c673bdf7fbddf7bffffffe37dfef3da7bdfeff79dfd674f6b

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x16198c6a20]

def area2 : Nat := 0x208080020004240000000820000010900000000c2462900000000000000000000000000000000000000000000000000000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : (area0 ||| (area1 ||| area2)) = mask 392 := by decide +kernel
  exact covers ▸ (checked0.join (checked1.join checked2))

end Seven.GateStar.Joint.F909

namespace Seven.GateStar.Bank

theorem r004011510 : AllLabels ⟨0,0,4⟩ ⟨0,1,1⟩ ⟨5,1,0⟩ :=
  Masks.labels Hubs004N.fits Hubs011F.fits Hubs510F.fits Hubs004N.sound Hubs011F.sound Hubs510F.sound Joint.F909.complete.read

end Seven.GateStar.Bank
