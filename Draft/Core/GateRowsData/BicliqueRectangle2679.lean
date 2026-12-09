module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs035NSound
public import Draft.Core.GateRowsData.Hubs414FSound
public import Draft.Core.GateRowsData.Hubs533FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2679

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs533F.chart Hubs414F.chart
abbrev Covered := Masks.Cover ⟨7,49,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3417a2e4a208, 0x33390415667a, 0x3257611c400a, 0x3367da08aa1e,
   0x31566260f20b, 0x2bb471242808, 0x2f24c2049044, 0x329791bc8841,
   0x33e75a484210, 0x34692bf58e41, 0x2f45cac49640, 0x3215c8d81608]

def area0 : Nat := 0x5fee35fb7a202ff71afd1d10100442dc00039ffdc6bfff45a3410014004823a08cffde27f7d1c46dd75239

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x2f067a60aa41, 0x2cf4c1e48833, 0x299481002e10, 0x32b742005c20,
   0x2fb6ba090255, 0x3418ab0d6e10, 0x321642d0aa0a, 0x69afd5da490c10,
   0x32e92aecf40b, 0x3315da38fe47, 0x33e823ad9a8e, 0x2f8791204808]

def area1 : Nat := 0x48c1428600014fe0216f352010084021402043d92858e3582062900811a7d4fd070aebd72b3b878a1c6

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x34d79a048e2c, 0x34179190420f, 0x1a44219e79, 0x2fb74344f20f,
   0x32948204aa0b, 0x315662ed1c40, 0x32b741e45c20, 0x299481542e10,
   0x2f779274f21d, 0x33a7925caa09, 0x2fb5d200682f, 0x3396a3309820]

def area2 : Nat := 0x20009002000068440040000001809202e00a1200481030f5150aa442187802b4426158c01dcaab402e00

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x2fb75a388e41]

def area3 : Nat := 0x2000010000b8000000000000000000000000000000000000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,5⟩ ⟨5,3,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,3,5⟩ ⟨5,3,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2679

namespace Seven.GateStar.Bank

theorem r035533414 : AllLabels ⟨0,3,5⟩ ⟨5,3,3⟩ ⟨4,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs035N.fits Hubs533F.fits Hubs414F.fits Hubs035N.sound Hubs533F.sound Hubs414F.sound false 2 Joint.F2679.selected Joint.F2679.complete

end Seven.GateStar.Bank
