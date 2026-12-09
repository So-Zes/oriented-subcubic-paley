module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs230FSound
public import Draft.Core.GateRowsData.Hubs244FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F445

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs230F.chart Hubs244F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x685006318cb045, 0xcfe0cea74ad51a0c, 0x1a03d9d26f2987c220d, 0x688f067284c635,
   0x5f8c65120cf035, 0xd5688994aa142c11, 0xcae551b803645822, 0xd361d06652f9726e,
   0x183bc10a782b9341802, 0x1a952e1c6f338b44401, 0x1a241d8c7d280f8640c, 0xd1e5500773194e63]

def area0 : Nat := 0x149b172c19dde2c500146c502

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xc01e0743195c7e22, 0xd2e830b6aaf96a36, 0xd2e6524872fcca53, 0xd11fef34c98c4402,
   0xcb62cf04c9e04211, 0x18e439aec75f0a41802, 0x1a8c418e803894c800c, 0x1a5c419ec8469405217,
   0x1a6c859cb5549cc7836]

def area1 : Nat := 0x1000002402041008f8a00889

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨2,3,0⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨2,3,0⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F445

namespace Seven.GateStar.Bank

theorem r001230244 : AllLabels ⟨0,0,1⟩ ⟨2,3,0⟩ ⟨2,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs230F.fits Hubs244F.fits Hubs001N.sound Hubs230F.sound Hubs244F.sound true 0 Joint.F445.selected Joint.F445.complete

end Seven.GateStar.Bank
