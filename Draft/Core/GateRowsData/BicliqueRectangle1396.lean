module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs014FSound
public import Draft.Core.GateRowsData.Hubs403FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1396

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs403F.chart Hubs014F.chart
abbrev Covered := Masks.Cover ⟨28,14,196⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x85cbe75, 0x86a363e, 0x84e00aa, 0x941583e,
   0x8a6aa38, 0x8515438, 0x9d1b638, 0x87c7805,
   0x834e203, 0x8a6a403, 0x9d57c38, 0x852aa38]

def area0 : Nat := 0xfdbff5ffbfeebbdd77ffffdff6f7dbff3cf5153deff9efd6ffbefef7129b6d7f3df6fff3df6f71293ce3f39fcc3fbffedf

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x8d55438, 0x8995438, 0x8dcea3c, 0x89d5438,
   0x9614e38, 0x8850a3c, 0x8563806, 0x88ea403,
   0x8a95205, 0x9415c75, 0x8863670, 0x8bc4c3c]

def area1 : Nat := 0x76fbefbffffebffffbfffffff9afdf7f92fbbcaffbfffeebb0003f7fe5a7827e11fe7ffdfff3fe11f8272102f7be5a4820

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x9ad5205, 0x898e206, 0x8b55c75, 0xa884c3c,
   0x9e28e70, 0x84dc43e, 0x855cc03, 0x8bd0a3c,
   0x9385e3c, 0x9ae3670, 0x8b55438, 0x86dc405]

def area2 : Nat := 0xfddff7ff97ff7ffdfff7ffdff90ff9fff7ff4bff7bddf7f7fc436a3bfcff125cde7f3ffcfef3becff37dbceff3fc435104

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x9723670]

def area3 : Nat := 0x802200800000008020000000200800000008022008802200880220088022008802200800020080000000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| area3)) = mask 392 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join checked3))

end Seven.GateStar.Joint.F1396

namespace Seven.GateStar.Bank

theorem r011403014 : AllLabels ⟨0,1,1⟩ ⟨4,0,3⟩ ⟨0,1,4⟩ :=
  Masks.labels Hubs011N.fits Hubs403F.fits Hubs014F.fits Hubs011N.sound Hubs403F.sound Hubs014F.sound Joint.F1396.complete.read

end Seven.GateStar.Bank
