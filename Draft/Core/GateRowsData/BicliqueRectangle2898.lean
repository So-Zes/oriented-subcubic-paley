module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs114NSound
public import Draft.Core.GateRowsData.Hubs244FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2898

def table : Masks.Tables := Masks.Tables.stored Hubs114N.chart Hubs000F.chart Hubs244F.chart
abbrev Covered := Masks.Cover ⟨392,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6912e86bd14659, 0x34692a4d1441, 0x62aec490c84010, 0x67d1889bd12675,
   0x6ad267ebd16672, 0x6ad3e7abd1764e, 0x66cc3310e46020, 0x61ae44d8c43010,
   0x64d2582bf53659, 0x67cbb490f05008, 0x65d267eb00b210, 0x64cf56e26d1451]

def area0 : Nat := 0x28e62086932b6d699af7bfffd00090f824871fe24a3bfca0977faf7ea9fffff1cf1dffbda6218403442475fe0033dfc8ff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 392) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xcbdb8cf619544011, 0x67d156a2289230, 0x6ad257628cf451, 0x68d186eb512431,
   0x65d1582acce049, 0x67d2659988b810, 0x64ad44ea08b241, 0x66cec5d9a8c218,
   0x68d197ab314859, 0x68d1d7a2ecd449, 0x64d157630c7208, 0x67cf67630cc841]

def area1 : Nat := 0x7594978c535de227ad171fdfc22100008220c20429f5f49f6cbda2decb2b0ee8ecb3dc43ba04680a00840b400c242f23be

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 392) hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x64b19762a10441, 0xd392a82248c81006, 0x65cf56a24d0459, 0x66d0d7228d268a,
   0x69d15621c85008, 0x66d2e8caccf461, 0x69d05672484001, 0x6aacc61a089200,
   0x626bb491287008, 0x67cec4f234e010, 0x66b2574b809220]

def area2 : Nat := 0x38002210f001889ac0b513f047708400008294094010340192f01b682091f6410605a00e01250000000800800090414f6

theorem checked2 : Covered area2 :=
  Masks.Cover.product (Masks.Product.column 392) hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,1,4⟩ ⟨0,0,0⟩ false 1 &&& exteriorArea = Palette.area ⟨1,1,4⟩ ⟨0,0,0⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2898

namespace Seven.GateStar.Bank

theorem r114000244 : AllLabels ⟨1,1,4⟩ ⟨0,0,0⟩ ⟨2,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs114N.fits Hubs000F.fits Hubs244F.fits Hubs114N.sound Hubs000F.sound Hubs244F.sound false 1 Joint.F2898.selected Joint.F2898.complete

end Seven.GateStar.Bank
