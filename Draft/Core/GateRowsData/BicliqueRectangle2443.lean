module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs214FSound
public import Draft.Core.GateRowsData.Hubs434FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2443

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs434F.chart Hubs214F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x695257f3518268, 0x68b027a379142c, 0x68d267eb511461, 0x66d2e8ab71868a,
   0x66d0d619885008, 0x68b007eb1d445f, 0x69ad2341449a1b, 0x67cc9622fcd226,
   0x6890251a890c37, 0x68cc6532484e16, 0x68cdc51a4cd461, 0x68aa6459e8c216]

def area0 : Nat := 0xeb800009c800004b5ebfc9da28b6ada2fa1effebfcff8000297a017567f0003cfb00f90c351c5659e3ec83c53fff7f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x68b0d84281142c, 0x668dc6dafcd226, 0x6950c683046a34, 0x62b1463a88be16,
   0x604a3319245827, 0x695116a3051a37, 0xd19b6c6531b4c259, 0x6950b339889a2f,
   0x69d4392a086808, 0x68afd760d45816, 0x62ac35199cbe16, 0x69d4583a18ca2c]

def area1 : Nat := 0x5314000631208a8a6a9ca1480948230aadabf7e533471308600000000a7aca3820310dd30d041baee000c63754dd92ec23

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x699268632d0461, 0x6991187b6992c3, 0xc5e2ad5662ecc41b, 0x6950c64aed4a51,
   0x69d4d8036cce4f, 0x69b25690d0621b, 0x688a651a186e08, 0x67314502483016,
   0x66d0d7eb6c6e27, 0x69adc4d9a0ba10, 0x66d15762485816, 0x620f566305143f]

def area2 : Nat := 0xc801a315b50000a81000028a56d45b42a00c8f521408108000800001300d6942482da15e5129000098a46e424a1380

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x62acc652dcf42c, 0x628d33d1a86e27, 0xd2e47156629c922c]

def area3 : Nat := 0x200432904000000004900000432c09000000000000000000000000000000000000000000000000000000000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,3,4⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,3,4⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2443

namespace Seven.GateStar.Bank

theorem r034434214 : AllLabels ⟨0,3,4⟩ ⟨4,3,4⟩ ⟨2,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs434F.fits Hubs214F.fits Hubs034N.sound Hubs434F.sound Hubs214F.sound true 0 Joint.F2443.selected Joint.F2443.complete

end Seven.GateStar.Bank
