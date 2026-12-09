module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs144FSound
public import Draft.Core.GateRowsData.Hubs443FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1055

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs443F.chart Hubs144F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x31d6e1c87231, 0x3568abf5c8a3, 0x34d8cc34e432, 0x3568ea28c451,
   0x339721c0d415, 0x34e7230cc839, 0x339803c0e203, 0x3568b2a54262,
   0x3469b3f55672, 0x315782203605, 0x35639188a201, 0x31d72310d402]

def area0 : Nat := 0x110655e7fef7f530fdffdfffeffffff7fffffffffffff7ffb1fd5ae5d37eff0003ffffdff75dfbffe7fffffffffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3568ebf5463b, 0x31c6e21ce061, 0x356a33f5caab, 0x346869c86401,
   0x2fd75b885e1b]

def area1 : Nat := 0x8b0000d6ff3ff739d2d12a590e5dbedad6f2ae2b4befbfff261000000001a4000000026d0100049013025209240610980

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨4,4,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨4,4,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1055

namespace Seven.GateStar.Bank

theorem r004443144 : AllLabels ⟨0,0,4⟩ ⟨4,4,3⟩ ⟨1,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs443F.fits Hubs144F.fits Hubs004N.sound Hubs443F.sound Hubs144F.sound true 0 Joint.F1055.selected Joint.F1055.complete

end Seven.GateStar.Bank
