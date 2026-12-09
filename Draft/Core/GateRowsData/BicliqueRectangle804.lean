module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs140FSound
public import Draft.Core.GateRowsData.Hubs441FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F804

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs140F.chart Hubs441F.chart
abbrev Covered := Masks.Cover ⟨7,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x31d732b0ec75, 0x3568b3859002, 0x18f3887a04, 0x18eab07406,
   0x353720e82411, 0x1a82b10e3d, 0x353809d0d802, 0x356a9b955604,
   0x3013217c802a, 0x337459489620, 0x356561d8e459, 0x1732b0ea3a]

def area0 : Nat := 0x10c502010c20218000431c0000200086000000000000000000000000000000000000000000000000000000007df779ff4efbffffffd57fc6fdfde4b7bcff9df61f596ebfe043019644183b60674104492019408100000001040443c1b66ff33bff6ffbffefffdd7cffe5bdefff3efe7df2df54bebfe7ff75bff6ffbf7ffffdd7dffe5bdcfff1efffdf6df5dfe9f6

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x31e8e390ec02, 0x31e681647602, 0x350729ec7a3c, 0x3507da947433,
   0x31d56aacec02, 0x31e7097c0a01, 0x351721d0e43d, 0x356a8c695a39,
   0x3568f4755802, 0x3528c394ec72, 0x1569d87604, 0x31c8c1d47404]

def area1 : Nat := 0x4252c2b022640190450090042c2b020640151640000001004000000000000000000000000000000000000000000000000026c8b5b2008a62806ec33b6e09020002a73a068c3896f029b76ded6f3ff64319a6de591ff2f7f0a264115b6de553ff1c25802100608210444a38218808100608230450a680000000000b4efd6f3cb3c67da7fe7bb6f3d2f0823c77aa69c6dbff0c21e2f9b1f3fede76d05fc3bbde1f560207a77f16ce7dada129f

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x2e6529d8742a, 0x356a81d07400, 0x31e640e44602, 0x18d384e63e,
   0x18eb99503b, 0x1a8c795802, 0x3176f23cd808, 0x356a8ab47403,
   0x31d8d384ec04, 0x3515a1d80802, 0x356733907a10, 0x1a82acec3d]

def area2 : Nat := 0x10844d390ec4a630a58c5429242333d102032bc00000004504a78cd2810f8e632acaf501a246329890cb02148f00003e5cb2d4d2f30f04a634e7df7f2f4d2633d9030f7fedafb9140004a78ada03022ae22a92f602b02da008008a000c0b00283a5c5af485111e24a622a9af542b004033d10aa30ac0b00003a5c22dc7ffb2bdece14cdfd7d3d67bb3b09451575c9cdbb94450

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x18eb99583a, 0x31a732ac8a42]

def area3 : Nat := 0x6581b00000000040012400001000000000000012400001b60000000000000000000000000000000000000000000000000008000088a60a602440040000291000000000000040002022000000000000000000000000000000000000000000000000006d81b088a60a6064412400003910000000000012400021b606d81b088a60a6064412400003910000000000012400021b6

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨1,4,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨1,4,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F804

namespace Seven.GateStar.Bank

theorem r002140441 : AllLabels ⟨0,0,2⟩ ⟨1,4,0⟩ ⟨4,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs140F.fits Hubs441F.fits Hubs002N.sound Hubs140F.sound Hubs441F.sound false 2 Joint.F804.selected Joint.F804.complete

end Seven.GateStar.Bank
