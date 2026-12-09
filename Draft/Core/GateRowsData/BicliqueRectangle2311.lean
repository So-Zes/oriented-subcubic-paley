module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs025NSound
public import Draft.Core.GateRowsData.Hubs144FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2311

def table : Masks.Tables := Masks.Tables.stored Hubs025N.chart Hubs000F.chart Hubs144F.chart
abbrev Covered := Masks.Cover ⟨343,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x192b50a228, 0x31970b50a030, 0x3469f2ece218, 0x31579384d403,
   0x315760c46000, 0x2fd711245418, 0x34672b3d5428, 0x3366e1383000,
   0x193350a228, 0x2eb7330ce051, 0x3016eb510030, 0x348439a88018]

def area0 : Nat := 0x51b383d80f3fffb45f83c28f0000000000000fffffbdf7f7fc93804d5ab225ffeffffdfffffffffffbffff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 343) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x192b914631, 0x31d520f06028, 0x1a34753610, 0x1a330cc441,
   0x3526e2e55031, 0x33e723118651]

def area1 : Nat := 0x248001a4027018c021004288400468e11b6405bbb7f480001000000020670987323000000001ebce9

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 343) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,5⟩ ⟨0,0,0⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,5⟩ ⟨0,0,0⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2311

namespace Seven.GateStar.Bank

theorem r025000144 : AllLabels ⟨0,2,5⟩ ⟨0,0,0⟩ ⟨1,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs025N.fits Hubs000F.fits Hubs144F.fits Hubs025N.sound Hubs000F.sound Hubs144F.sound false 1 Joint.F2311.selected Joint.F2311.complete

end Seven.GateStar.Bank
