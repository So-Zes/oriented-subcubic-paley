module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs035NSound
public import Draft.Core.GateRowsData.Hubs415FSound
public import Draft.Core.GateRowsData.Hubs433FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2637

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs433F.chart Hubs415F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xc919ac05c9282810, 0xd3e82b94690c4220, 0xd06490f749fc1408, 0x64ab047160640c,
   0x65eeb5d9e0c811, 0x60ef0649e88e22, 0x68313823a4920c, 0x67b225b9bc8a21,
   0xcc610b94690c1408, 0x66504672ccf234, 0x6672475a54f011, 0x65508782e48e22]

def area0 : Nat := 0x1a449488100fdb1004ba5bf68

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x65f205c9b88622, 0x656f24a9e8aa14, 0x610f251254980a, 0x60ecf5bad4f20c,
   0x682f6652e51c0c, 0x5d2cc4a1e88a1a, 0x650f441928822d, 0x5f2ce46a08b229,
   0x64ab047128660c, 0x66707612550e7f, 0x675325ca344417, 0xcfe08f07611c5c22]

def area1 : Nat := 0x10400000100104c00045a1017

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xbe1e0dd5311c440c, 0xba58ab54a2449445, 0xba53c94469e89445]

def area2 : Nat := 0x2000000004080

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,5⟩ ⟨4,3,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,3,5⟩ ⟨4,3,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2637

namespace Seven.GateStar.Bank

theorem r035433415 : AllLabels ⟨0,3,5⟩ ⟨4,3,3⟩ ⟨4,1,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs035N.fits Hubs433F.fits Hubs415F.fits Hubs035N.sound Hubs433F.sound Hubs415F.sound false 2 Joint.F2637.selected Joint.F2637.complete

end Seven.GateStar.Bank
