module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs040FSound
public import Draft.Core.GateRowsData.Hubs234FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F626

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs040F.chart Hubs234F.chart
abbrev Covered := Masks.Cover ⟨7,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x11d9caac20, 0x1213923a08, 0x11e8e55610, 0x1162cc0059,
   0x1000c12659, 0x138ad00049, 0x1195589220, 0x119c752408,
   0x1192add810, 0x1338c5a892, 0x1330487293, 0x11bb10d449]

def area0 : Nat := 0x27e792969a70902cab6b96b9e

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1004dd2420, 0x1273b48208, 0x16f2d00049, 0x1002ac6210,
   0x1000618859, 0x119199d810, 0x100aac0059, 0x1190cd2408,
   0x10bc75e820, 0x10cd58f410, 0x108c74e493, 0x1112adc926]

def area1 : Nat := 0x3b4e3d53b4e26c834c3478b72

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x10655872f5, 0x100cdd2420, 0x10227c9210, 0x10122e0a93,
   0x10237a4cb3, 0x105474e493, 0x119249c849, 0xd598808,
   0x131acc6210, 0x11919a4c10, 0x1320cd2608, 0x1190c56608]

def area2 : Nat := 0x3e77d07ae334971219c005415

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1004758808, 0x1189caac20, 0xc14d4b3]

def area3 : Nat := 0x1000400090660081040000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| area3)) = mask 98 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join checked3))

end Seven.GateStar.Joint.F626

namespace Seven.GateStar.Bank

theorem r002040234 : AllLabels ⟨0,0,2⟩ ⟨0,4,0⟩ ⟨2,3,4⟩ :=
  Masks.labels Hubs002N.fits Hubs040F.fits Hubs234F.fits Hubs002N.sound Hubs040F.sound Hubs234F.sound Joint.F626.complete.read

end Seven.GateStar.Bank
