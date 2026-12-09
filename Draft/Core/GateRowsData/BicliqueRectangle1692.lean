module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs044FSound
public import Draft.Core.GateRowsData.Hubs202FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1692

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs044F.chart Hubs202F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3368694c6028, 0x3156cb550a30, 0x624a74d8ec5013, 0x337890fc6228,
   0x2d94d96ca628, 0x315519b4bc28, 0x336873154e29, 0x336429b8b618,
   0x34e8ab553630, 0x3368d394e02d, 0x3479c434dc61, 0x3378918ca229]

def area0 : Nat := 0xeb34000175baff203b6fffff3bffefffbfffffe6fffffffff290010205509f72038b77fffc9ff2fffbffaffeffffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3186aac09a30, 0x2fd5296c5013, 0x3156928cbc28, 0x3538f394c425,
   0x33865b113e30, 0x3477eb557a6e, 0x3436ca9d0a28, 0x2f072a8d125e,
   0x30e4d1d8742b]

def area1 : Nat := 0x71e55b8529208492c411d75e35bc500349434e45b8520290a8029927ffd0003ffbbdf725bffd6ffdfdeaf7efd3fe5b

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨0,4,4⟩ true 1 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨0,4,4⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F1692

namespace Seven.GateStar.Bank

theorem r013044202 : AllLabels ⟨0,1,3⟩ ⟨0,4,4⟩ ⟨2,0,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs044F.fits Hubs202F.fits Hubs013N.sound Hubs044F.sound Hubs202F.sound true 1 Joint.F1692.selected Joint.F1692.complete

end Seven.GateStar.Bank
