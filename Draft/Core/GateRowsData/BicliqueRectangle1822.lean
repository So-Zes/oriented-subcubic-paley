module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs112FSound
public import Draft.Core.GateRowsData.Hubs314FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1822

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs314F.chart Hubs112F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6a6ad380f83e1e, 0xd45ca761e8781e0b, 0x63ce5551c0761f, 0x6a6e5550f05027,
   0x632c4569d08838, 0x6a11c731f47a0b, 0x3518d38d583e, 0x650f072a98ec3b,
   0xc69ca731d8781e0b, 0x6a95072aa8e80b, 0x6a6ad408f80602, 0x6a0e256240ea28]

def area0 : Nat := 0x16d0100946451c969c90a042050d347e422021810800005b416d0182943c482169c7df162219f043800012dc6d910805b6

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6ab5364ab4ec02, 0x68af9729d8b03b, 0x6ab18732b95a2c, 0x6a71e561c4760a,
   0x630ae541bcc001, 0x6a4e33a0f87401, 0xb9958761d8781e0b, 0xd4e3ca8220781e08,
   0xd41ccd35d9e82e0f, 0x6a91b68b2d5002, 0x604e54a1e0ec3b, 0x6a91879b5c7405]

def area1 : Nat := 0x14cd4014a440c224b08c22fa42940248d69945d45104a08032100000025400808610510404010435c0080000120242c8c0

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x638e6540f4260f, 0x6a71e79aa0a81e, 0x630e370a207604, 0x6a119560f45014,
   0xd41c27d2b8cc1e04, 0xd457aba3b0ec3e1e, 0x3518d2b0ea3e, 0x3518d38d5875,
   0x3518d2b0e638, 0x35083b99543d, 0x6a119571107e04, 0x6ab1855204fc01]

def area2 : Nat := 0x88c621a80204018004401002a00a0000421000221a802c00012705b85414186248c411920442010044c34064000068099f

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x6a11c712b52201, 0x638e53b0e05c0b, 0x6a4e54d1d87e01, 0x6a6ec4a9d87420,
   0x6a0d1571d40802, 0x6a11070ab4ae3b, 0x6a119560f4581f, 0x6a318551cc4e0d,
   0x6a91a732a02c13, 0x6a318562247621, 0x63cde541cca82c, 0x6a4e3569d00801]

def area3 : Nat := 0x1ca0080386c24824080001080000201842026e820012c020840064031412009849a4170000000000012414960020400016

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x6a71c708f80401, 0x63ca93a8e80802, 0x66ce65d1e07613, 0x6a0e3561f47a27]

def area4 : Nat := 0x80000008000000000248000021820800000000008000000000000002500000012

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨3,1,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨3,1,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1822

namespace Seven.GateStar.Bank

theorem r013314112 : AllLabels ⟨0,1,3⟩ ⟨3,1,4⟩ ⟨1,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs314F.fits Hubs112F.fits Hubs013N.sound Hubs314F.sound Hubs112F.sound true 2 Joint.F1822.selected Joint.F1822.complete

end Seven.GateStar.Bank
