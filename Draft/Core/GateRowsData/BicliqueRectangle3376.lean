module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs330FSound
public import Draft.Core.GateRowsData.Hubs345NSound
public import Draft.Core.GateRowsData.Hubs511FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3376

def table : Masks.Tables := Masks.Tables.stored Hubs345N.chart Hubs330F.chart Hubs511F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6770968204ae1e, 0xd09ecee539ec960b, 0xcbe12ef579f4903b, 0xd4214ef4c1508409,
   0xd0234ff7429d2009, 0x19c47dd084258e0520b, 0xca630bd421dcac12, 0xcc212ad4294c3c0f,
   0xd0e42ff769f48809, 0x1a04796ca8509f46a0f, 0x652ed4c1ec8809, 0x6990977a60fa09]

def area0 : Nat := 0xa3e0819a166658d1e2f9df

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xbedde9c3b9105a01, 0xc0de6e254a149012, 0xd1df8c6561d4ae1d, 0xd4e12d95a1b83c0b,
   0xcee24d8448f43a19, 0xbdd4a98409509629, 0xce1fee25b204962b, 0xcc212ba3894c340c,
   0xce206e856a14bc09, 0xd4e24d957a2c9012, 0xcb63cde4e240b61d]

def area1 : Nat := 0x17810075757010c00e0000400

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨3,4,5⟩ ⟨3,3,0⟩ false 2 &&& exteriorArea = Palette.area ⟨3,4,5⟩ ⟨3,3,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3376

namespace Seven.GateStar.Bank

theorem r345330511 : AllLabels ⟨3,4,5⟩ ⟨3,3,0⟩ ⟨5,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs345N.fits Hubs330F.fits Hubs511F.fits Hubs345N.sound Hubs330F.sound Hubs511F.sound false 2 Joint.F3376.selected Joint.F3376.complete

end Seven.GateStar.Bank
