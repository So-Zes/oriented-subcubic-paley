module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs143FSound
public import Draft.Core.GateRowsData.Hubs435FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1029

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs143F.chart Hubs435F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x11a550e2ab, 0xc740c39, 0xaac0a72, 0x1051d5c639,
   0xd5806e4, 0x10146dc039, 0x1029d40c39, 0x101ab87072,
   0x1009be3600, 0x10135d5c00, 0x1018f15c00, 0x1023895c00]

def area0 : Nat := 0xe5bd7dfdfffef3f4fffffffff7bffbdfd7ff49fe7fddfd051e4bff7ffd7ff7ffdfff7ffdfff7ffdfff7ff4bff7ffdfc000

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x9caa839, 0xb923272, 0x8e63600, 0xb915639,
   0x11c0c4e2ab, 0xc75c872, 0x10b016a839, 0xd58e439,
   0x1035555672, 0x101c70e439, 0x8b8e2ab, 0xd5a3aab]

def area1 : Nat := 0xfff7fdfefbffff7ffdbfffffffffeffdfffffffbfffff7ffffff7fdfffbfff7ffffbfffffffffeffffffffffffffff7fff

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x100b8e3272]

def area2 : Nat := 0x1080526800c4208008000908652f0000000000000090840001080526800c4208008000908652f000000000000009084000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : (area0 ||| (area1 ||| area2)) = mask 392 := by decide +kernel
  exact covers ▸ (checked0.join (checked1.join checked2))

end Seven.GateStar.Joint.F1029

namespace Seven.GateStar.Bank

theorem r004143435 : AllLabels ⟨0,0,4⟩ ⟨1,4,3⟩ ⟨4,3,5⟩ :=
  Masks.labels Hubs004N.fits Hubs143F.fits Hubs435F.fits Hubs004N.sound Hubs143F.sound Hubs435F.sound Joint.F1029.complete.read

end Seven.GateStar.Bank
