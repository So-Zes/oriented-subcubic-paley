module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs121FSound
public import Draft.Core.GateRowsData.Hubs404FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1872

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs404F.chart Hubs121F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x67903752fca83c, 0x6630479ac4fa24, 0x698f6552443e0d, 0x65b21719304c13,
   0xd3224912606c1e0b, 0x6a4fb742a87e0b, 0xbb1a2a94c204d058, 0xd2608e06fa441e0b,
   0xcbdd4d257a40ea4c, 0x6531965a40440f, 0xce5f0cb481c03c0f, 0xcc5d0bd3989c3c18]

def area0 : Nat := 0x92000002822fb5092af30922002ca9626b7be622143b0af8000202a0000f7d800e48b457c5880201c47922c40345fa7ff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xd15eccb240fc1601, 0x600f04ca04f03f, 0x67ad25e2443e0d, 0x5f2ea489f8903e,
   0xcf5faea692dd2278, 0xd39e0c7488fc260d, 0xbd5d0aa3796c8801, 0xcc65b045baa8fa58,
   0xc71e099409d0580a, 0xcc647067116c981e, 0x650e871a44983f, 0xcb64ae852a44421f]

def area1 : Nat := 0x710c020000196c000110d64de030613192065d8938705d126000000000010420000a52b08c012400a90f791621a51c5a52

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x604de58a410a0f, 0x60eea58244903e, 0xcb6269038180500f, 0xc35d47e2c0dc3e13,
   0xc8dd0b53e9cc3c0a, 0xcaa32e06a2441a01, 0xca95081220b04e1a, 0xd51eae871204c444,
   0xcca431e5da9cee1f, 0x65b1b71a40980f, 0x6631e79ac4fa0f, 0x65700752a8e21e]

def area2 : Nat := 0xda0000000041c000208a80221d2003001982ee00a8c2261951d4000942362d00015ff02c45295b0403214f169c8af00d4

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x67b20731b8ae13, 0x656f068a88fc58, 0x5f6cb54a450c1e, 0x67b06752f87c21,
   0x65b076e2dd2253, 0xc01d4a23419c9848]

def area3 : Nat := 0x8042000000000000c6312a4446000084811c0cc010808000000000000008700000000840000000088721002102048000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨4,0,4⟩ true 0 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨4,0,4⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1872

namespace Seven.GateStar.Bank

theorem r013404121 : AllLabels ⟨0,1,3⟩ ⟨4,0,4⟩ ⟨1,2,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs404F.fits Hubs121F.fits Hubs013N.sound Hubs404F.sound Hubs121F.sound true 0 Joint.F1872.selected Joint.F1872.complete

end Seven.GateStar.Bank
