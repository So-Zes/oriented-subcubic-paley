module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs015NSound
public import Draft.Core.GateRowsData.Hubs154FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2060

def table : Masks.Tables := Masks.Tables.stored Hubs015N.chart Hubs000F.chart Hubs154F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x654a44d9a8a818, 0x6992f83ac10e2a, 0xd52551c51a381806, 0xd4a5f24711287c28,
   0x632d455984440c, 0xcb23683381842203, 0x65f0f772c0aa11, 0xbf5d2e3709286003,
   0xcce33077030ca838, 0x654e3552345c0c, 0x6a5427b3a47c11, 0x636a3311281806]

def area0 : Nat := 0x25bedfa95effffef833e0a9db

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6a92f86b0cea54, 0x69d1983b8d8677, 0x6a50d72188a845, 0x638c461a0cee39,
   0xd05d2e3582a4e230, 0xd19fac23b9542207]

def area1 : Nat := 0x200100050400120a9d016469c

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,5⟩ ⟨0,0,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,5⟩ ⟨0,0,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2060

namespace Seven.GateStar.Bank

theorem r015000154 : AllLabels ⟨0,1,5⟩ ⟨0,0,0⟩ ⟨1,5,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs015N.fits Hubs000F.fits Hubs154F.fits Hubs015N.sound Hubs000F.sound Hubs154F.sound false 2 Joint.F2060.selected Joint.F2060.complete

end Seven.GateStar.Bank
