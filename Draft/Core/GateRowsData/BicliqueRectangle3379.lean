module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs033FSound
public import Draft.Core.GateRowsData.Hubs355NSound
public import Draft.Core.GateRowsData.Hubs414FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3379

def table : Masks.Tables := Masks.Tables.stored Hubs355N.chart Hubs033F.chart Hubs414F.chart
abbrev Covered := Masks.Cover ⟨343,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x628a3489841a08, 0x342883492458, 0x34c78284d249, 0x6994282ba96669,
   0x672fd6e130401f, 0x33d692804018, 0x342822449208, 0x33d823b18469,
   0x339782789820, 0x34c9f2cd0c3f, 0x34082afca00d, 0x2fc752c52410]

def area0 : Nat := 0x79fec7efd7b82fdbfbe7fffff7af36a550d16f7fffffffecf9eccfc156287fdfeedffbffff6ffbf5957fbf

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 343) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3397a26c821f, 0x32e86acd224d, 0x3056baec9808, 0x68104763a4d420,
   0x34c8a3d0de13, 0x33e823b0d420, 0x344883b8b010, 0x69aa14f2487e08]

def area1 : Nat := 0x3c93edbf907dd681c3e4c80f780d5b317c0d2896f1ceb67f54c0600103000134ff77af4265bc541f7ec079

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 343) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨3,5,5⟩ ⟨0,3,3⟩ false 1 &&& exteriorArea = Palette.area ⟨3,5,5⟩ ⟨0,3,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F3379

namespace Seven.GateStar.Bank

theorem r355033414 : AllLabels ⟨3,5,5⟩ ⟨0,3,3⟩ ⟨4,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs355N.fits Hubs033F.fits Hubs414F.fits Hubs355N.sound Hubs033F.sound Hubs414F.sound false 1 Joint.F3379.selected Joint.F3379.complete

end Seven.GateStar.Bank
