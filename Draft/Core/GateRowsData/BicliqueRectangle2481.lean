module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs241FSound
public import Draft.Core.GateRowsData.Hubs443FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2481

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs443F.chart Hubs241F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x68f156e26d1410, 0x69cfd641f8b435, 0x68d046e2d5386b, 0x5f0d9669a8a215,
   0x650fd6e208c259, 0x66d01642691830, 0x664f9662751641, 0xc9a1ed5621fcc85a,
   0xd39f2c84ea482c10, 0x69d2087374c21f, 0x66cff6e26cc220, 0x61acb519f0c632]

def area0 : Nat := 0x2ce0961077bbec2ca0ab90d74feea4bbafc8fb802c000000352d0061425ada00e619871cdfbe6c23dfffcff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xce94494491ac340d, 0x68d3e73b0cd410, 0x675066e990641a, 0xd125116763585a13,
   0x66506642d4c830, 0x690d6661ac8c1c, 0x675066f2510441, 0x66d016724d1835,
   0xbf5f4c83f1685e28, 0xd2e632085b75669d, 0xcddeeea539f05e0e, 0x62af566b0cf428]

def area1 : Nat := 0x100c20005581ce1f8dc6357194a21515783750d662351d195409200016f300003db10044875bfd091562d250794c6d7

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x650fd6e1acb220, 0x67efd7621c6e2d, 0x696f26caf8dc43, 0xcde2edb4a1903410,
   0xca1ecde6c20c5a10, 0x69cd9619888218, 0x67edc61a1c9c27, 0x6691573a906428,
   0x690f1749fcd646, 0x602d666a30b44a, 0x67cd46229cfe23, 0x690f56326d0646]

def area2 : Nat := 0x2900003b7d000300900021f0001037880202080950af0210a107000021890060026a5e50f482f31d2558003277e537

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x5fac8469b8b42a, 0x5eacd539f05408]

def area3 : Nat := 0x6110000000080200008000000842410080000008420101844

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2481

namespace Seven.GateStar.Bank

theorem r034443241 : AllLabels ⟨0,3,4⟩ ⟨4,4,3⟩ ⟨2,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs443F.fits Hubs241F.fits Hubs034N.sound Hubs443F.sound Hubs241F.sound true 0 Joint.F2481.selected Joint.F2481.complete

end Seven.GateStar.Bank
