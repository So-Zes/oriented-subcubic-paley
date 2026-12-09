module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs003FSound
public import Draft.Core.GateRowsData.Hubs012NSound
public import Draft.Core.GateRowsData.Hubs154FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1443

def table : Masks.Tables := Masks.Tables.stored Hubs012N.chart Hubs003F.chart Hubs154F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd12731c6cad55c9a, 0xce1f2e2572142802, 0x69b026daf89e21, 0xc7a23045c29cf85f,
   0x6970b531b4be0a, 0x68b0e69afd0c14, 0x616c65017c4214, 0x5f2cd512307c1b,
   0x5f2e3539f07c0a, 0xd3672e2318582806, 0x632ff631c49821, 0x5c4aa53a446a0a]

def area0 : Nat := 0x41a162c599d60c583162c4e8

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x636e36ca64dc43, 0x665206dac4b44c, 0x68ef14a1d47c14, 0x650ff719d4b421,
   0x663065fa14a61a, 0x6651c6da88a62f, 0xd354e8c1a86c160a, 0xd3562711e084340a,
   0xc8e04db428e83e14]

def area1 : Nat := 0x19a108191126d200099288503

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,2⟩ ⟨0,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,2⟩ ⟨0,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1443

namespace Seven.GateStar.Bank

theorem r012003154 : AllLabels ⟨0,1,2⟩ ⟨0,0,3⟩ ⟨1,5,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs012N.fits Hubs003F.fits Hubs154F.fits Hubs012N.sound Hubs003F.sound Hubs154F.sound false 2 Joint.F1443.selected Joint.F1443.complete

end Seven.GateStar.Bank
