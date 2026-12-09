module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs141FSound
public import Draft.Core.GateRowsData.Hubs233NSound
public import Draft.Core.GateRowsData.Hubs335FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3244

def table : Masks.Tables := Masks.Tables.stored Hubs233N.chart Hubs335F.chart Hubs141F.chart
abbrev Covered := Masks.Cover ⟨7,49,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x35672990bc57, 0x35686aed4031, 0x31d72374e42a, 0x35687b907232,
   0x2fd6a1649a00, 0x3566226c401b, 0x356351046e18, 0x31d601c8c839,
   0x34e7226cbe49, 0x2f16ea286230, 0x35380b500400, 0x346571c87215]

def area0 : Nat := 0x5f000e788b32011a160158bd744d0d76244480c685cf122f586063e7abdcaa503052d1ff014c00d1aac5eb

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3538a9902c01, 0x31e70300c838, 0x31d722acec32, 0x336568c84e04,
   0x2e46e9c8b800, 0x34f559c82a00, 0x353934795a04, 0x34f723215672,
   0x31d561c8b800, 0x3568eb213603, 0x34687c19a831, 0x3516ea286014]

def area1 : Nat := 0x6f920210324ff4ab010c001e3bc080851a883d224042002018900000c6b24402b1301583fe23580000cdff

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x2dd439c87200, 0x3538f2b4d201, 0x3538f2b49a04, 0x315559884c10,
   0x3568d3747200, 0x2e55f9d8de32, 0x3488e8e46400, 0x34f92b04c851,
   0x315399a4a830, 0x2a7479947a2a]

def area2 : Nat := 0x20357f404026901801a000000441f6017ab804068dfb0e00000306fddf2c00881ec00b510000412940005a

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨2,3,3⟩ ⟨3,3,5⟩ true 2 &&& exteriorArea = Palette.area ⟨2,3,3⟩ ⟨3,3,5⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F3244

namespace Seven.GateStar.Bank

theorem r233335141 : AllLabels ⟨2,3,3⟩ ⟨3,3,5⟩ ⟨1,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs233N.fits Hubs335F.fits Hubs141F.fits Hubs233N.sound Hubs335F.sound Hubs141F.sound true 2 Joint.F3244.selected Joint.F3244.complete

end Seven.GateStar.Bank
