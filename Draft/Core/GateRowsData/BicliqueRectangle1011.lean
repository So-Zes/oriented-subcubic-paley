module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs012FSound
public import Draft.Core.GateRowsData.Hubs140FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1011

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs140F.chart Hubs012F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x8d23ce4, 0x1008f55872, 0x9a15a39, 0xb90e639,
   0xc755872, 0x8b1caab, 0x105810e639, 0xaac7400,
   0x10b1d808ab, 0x1008123a72, 0xb063439, 0x1034695600]

def area0 : Nat := 0xffffdbffffffffdf7fffffffffffeffffdfd36fffffffefffefffdbfffffbfffffffffffbffffeffffffc32fb6dfffedff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xb26a672, 0x103b987400, 0x1190f55872, 0x118d415a39,
   0x10154dc839, 0xa21c200, 0x101d4c7400, 0x10708d5a39,
   0x1188f55872, 0x101006a672, 0x1008b95a39, 0x980e800]

def area1 : Nat := 0x79cfa46d0ff25de5ff25f6dfa01bd9ffa7e6db825e75db842ffff7dfda7fe73f79fe73fffe7ddf9cffff7dbfefef9ed251

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xd5a3439]

def area2 : Nat := 0x32cce932088a4a3184c9720000000000a4832dcc970000ebb32cce932088a4a3184c9720000000000a4832dcc970000ebb

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : (area0 ||| (area1 ||| area2)) = mask 392 := by decide +kernel
  exact covers ▸ (checked0.join (checked1.join checked2))

end Seven.GateStar.Joint.F1011

namespace Seven.GateStar.Bank

theorem r004140012 : AllLabels ⟨0,0,4⟩ ⟨1,4,0⟩ ⟨0,1,2⟩ :=
  Masks.labels Hubs004N.fits Hubs140F.fits Hubs012F.fits Hubs004N.sound Hubs140F.sound Hubs012F.sound Joint.F1011.complete.read

end Seven.GateStar.Bank
