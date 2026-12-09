module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs005NSound
public import Draft.Core.GateRowsData.Hubs110FSound
public import Draft.Core.GateRowsData.Hubs144FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1072

def table : Masks.Tables := Masks.Tables.stored Hubs005N.chart Hubs110F.chart Hubs144F.chart
abbrev Covered := Masks.Cover ⟨7,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x356439440602, 0x319721c86004, 0x2f4722905002, 0x301719c86022,
   0x3488ea8c7218, 0x2d4559700a01, 0x356a5bf5c8d4, 0x34662aad3872,
   0x2ab391448228, 0x3197230d7864, 0x31d6a3307230, 0x1ab4554608]

def area0 : Nat := 0xf6ae88affafdebffa7fcbffaffebf7affc3f6aeecbfeac5a0f6afdabf2affebffa67cbff2fcab862bfe9f6afecbfeac0000001119ffce7e39ebbfffffafff3fffe74bde3dd3954245a0f6bfd9ffaffdebffe77cbffeffbf96abfc1feeffdbfebfdaee22bd9bfeec7a2fefffbefeeffbbfefa70afe7dd39e2285a0863b5bdf6f9faafebbfbffea7dbefefbfaade3ffb9d63f98ef6afd9bffee7cbfefffffffefffbfffe74bfefffbbfeac000

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3468e9c45c03, 0x355a3465e4a3, 0x3568eab14651, 0x2e4550e45001,
   0x351a3475566a, 0x2e4520f8500c, 0x35491434e432, 0x354438e43218,
   0x2c8619d4e839, 0x3556aa2ca639, 0x1a34753610, 0x31d518e46004]

def area1 : Nat := 0x8a2bfdd6d27fc7fa6f5cfdf7ffddc737f9b820bfdf8a2a80bfebffddfd25df6faff1cddf7ffddc737fbfb28bfddee3eebbfebddccfce5ffefedd1c4df1ddec7ff3cb7b2895c4ee3ffbabf2ffdd7de7ffdfeef1cdff7fffdfff7fdb920ffddbf2bf3bff3ea98bd27fcbfa7e483fb7ea980003fdf820a69bff3e80b10040000002f935806483984c000b246f931006403000000034277cd6d25dd510071cddf577cdf776c913427fcd0000509

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x3465f2ace46a, 0x3547eab94679, 0x3468dbf55455, 0x2e46a30c7210,
   0x336868c84002, 0x31555a8c4805, 0x336964555a33, 0x6591555a6c7a33]

def area2 : Nat := 0x1775a0859c2b0859c20000000e38d9c2f4879e300010c2a085775b08c8c2b084000928a222e084000f487da3908aa62a0851450001d297ca4000f4a40000001d29da2400000000000001775a084000b0840000000000e084000f4878210000000a0840000001deb7ca59c2f4a40004309debda259c200010c200006310002202290008469080008210000000028600020800000282

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,5⟩ ⟨1,1,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,5⟩ ⟨1,1,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F1072

namespace Seven.GateStar.Bank

theorem r005110144 : AllLabels ⟨0,0,5⟩ ⟨1,1,0⟩ ⟨1,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs005N.fits Hubs110F.fits Hubs144F.fits Hubs005N.sound Hubs110F.sound Hubs144F.sound true 1 Joint.F1072.selected Joint.F1072.complete

end Seven.GateStar.Bank
