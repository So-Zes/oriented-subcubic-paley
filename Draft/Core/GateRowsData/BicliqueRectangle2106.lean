module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs015NSound
public import Draft.Core.GateRowsData.Hubs333FSound
public import Draft.Core.GateRowsData.Hubs424FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2106

def table : Masks.Tables := Masks.Tables.stored Hubs015N.chart Hubs333F.chart Hubs424F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6a74f80a908e2c, 0xc7a2cc045220d015, 0xc3e10e16eab10e2a, 0x3336ea90b823,
   0x3016eac90e2a, 0x674dd320e46407, 0x5c8c84ea1c641c, 0xd2235016b0b05027,
   0xd56690c703253a32, 0xd223d0569a1cf215, 0x64d1d80b59282a, 0x690f94a1ac2a00]

def area0 : Nat := 0xdff762d58bd3fdf9f7ffffab

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x5c8dd4ea1cb839]

def area1 : Nat := 0x6f01000000034

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,5⟩ ⟨3,3,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,5⟩ ⟨3,3,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2106

namespace Seven.GateStar.Bank

theorem r015333424 : AllLabels ⟨0,1,5⟩ ⟨3,3,3⟩ ⟨4,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs015N.fits Hubs333F.fits Hubs424F.fits Hubs015N.sound Hubs333F.sound Hubs424F.sound false 2 Joint.F2106.selected Joint.F2106.complete

end Seven.GateStar.Bank
