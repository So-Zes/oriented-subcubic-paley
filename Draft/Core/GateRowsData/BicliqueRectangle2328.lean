module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs025NSound
public import Draft.Core.GateRowsData.Hubs333FSound
public import Draft.Core.GateRowsData.Hubs414FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2328

def table : Masks.Tables := Masks.Tables.stored Hubs025N.chart Hubs333F.chart Hubs414F.chart
abbrev Covered := Masks.Cover ⟨343,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x15da388e1c, 0x1ab42190b2, 0x648cf288e04607, 0x33371a00d40e,
   0x34175ae4920e, 0x33e47154421c, 0x2b23a9448007, 0x31b67a38c255,
   0x355759e49241, 0x1a0a08aa0e, 0x346759c47206, 0x1791e4aa06]

def area0 : Nat := 0x7bdffe9ff014bdeffe03fe8d003c80971abfffffffbffffff8a761bdbad1ff7ffffffffffffffffffffffb

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 343) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x16eae51c0e, 0x2eb57228f240, 0x3086a33c7c1c]

def area1 : Nat := 0x3f80ff1000001f407f00600008c00d44000007d01fc00000000000003c0000000688162000ae02dec

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 343) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,5⟩ ⟨3,3,3⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,5⟩ ⟨3,3,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2328

namespace Seven.GateStar.Bank

theorem r025333414 : AllLabels ⟨0,2,5⟩ ⟨3,3,3⟩ ⟨4,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs025N.fits Hubs333F.fits Hubs414F.fits Hubs025N.sound Hubs333F.sound Hubs414F.sound false 1 Joint.F2328.selected Joint.F2328.complete

end Seven.GateStar.Bank
