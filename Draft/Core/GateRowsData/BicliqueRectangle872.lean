module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs150FSound
public import Draft.Core.GateRowsData.Hubs341FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F872

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs341F.chart Hubs150F.chart
abbrev Covered := Masks.Cover ⟨7,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1961c8ac09, 0x17d390f612, 0x1aa1ac802e, 0x177a58721d,
   0x1ab3b5080e, 0x1ab3e9cc09, 0x31a67acc3200, 0x1963b95673,
   0x1ab4792e79, 0x1a8c75c840, 0x18eb416879, 0x18eb605407]

def area0 : Nat := 0xfffffff14a77fd5fde94b57b55bd85271ef7bdff6bffffffeefebfff1eef7ff0698c2214a6dbf8a695a7738bf6b7feeffeffefdbf1e7b7ff5ffffbedffedbece6f5ef7fdffffdd77ffffffdfef1eff79f462ebcb16b55afcf6f5afeb3efefffffbfff31fdff165b7ff0493fff9efbdb68f6f5af779bfff9417ffeffffdee1e7b79f462fffe9efad2ecf6f5af779affeff7ffffffffdff0a6b7ff5ffebca41045becf6d56dfbffaebd967fff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1a433d5666, 0x18ebc95674, 0x1ab3855655, 0x1742008e09,
   0x1ab425dab2, 0x18d3dcf20e, 0x2fa55a7ce859, 0x1ab3747c1c,
   0x1ab1003a0b, 0x1999c8a419, 0x18ea910033, 0x2e53c8e46610]

def area1 : Nat := 0x7ffc108b24ec0354e7edf4924db3ba7dbfd7f7fbdb5945ffbffdef2b024110cf6ff39febaedbfde7ff7fde7eafb7becffa7fec1080242d2700036dbbacc0909a6ff377f6fffb1b40bfa7d66f29000110cf4fc000ebae5af5e7bf6f7d7eb796bacb68ff1ef2b100510cf6df105a2aedbfd63fd2fcf7ea293bedf6bff7ec23b00ec03f09ded7ee2eca7b21fcefff7fe4b7f2de63ff7c108b00ed2716d39c7feecdb7be7fdefef7ef3b7fe5f6b

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1ab4058a40, 0x196398aa12, 0x167ac8f674, 0x196384722a,
   0x1a9bdd5655, 0x1962ace61d, 0x1963c90876, 0x1ab378d81c]

def area2 : Nat := 0x5f9442000000000000000b08c4202082c235396c23108412030a3d2d36c0fbc86f2cb10002dbd9ee752d32c28211fe2fbd2083f3dc4377bdfcfa821aa4bdbfc437d2f608a821aa6efbd30a3f3fc437fbf84b2c230003d3fce3f92e308ac23826cfbe30a3f3dc437fbdfcfac21aa4bdbfcc37d2f708a821aa6efbd0002c230001baef848802aa4ada7020bd2e600ac23a20882230a3c2336c1bae06c2cb30002db79eedd2f32cac239feafbf

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨3,4,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨3,4,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F872

namespace Seven.GateStar.Bank

theorem r002341150 : AllLabels ⟨0,0,2⟩ ⟨3,4,1⟩ ⟨1,5,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs341F.fits Hubs150F.fits Hubs002N.sound Hubs341F.sound Hubs150F.sound true 2 Joint.F872.selected Joint.F872.complete

end Seven.GateStar.Bank
