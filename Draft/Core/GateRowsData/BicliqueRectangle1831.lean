module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs314FSound
public import Draft.Core.GateRowsData.Hubs544FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1831

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs314F.chart Hubs544F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x65d0579accae0f, 0x65315762403c10, 0x66b255d9e8601e, 0x5eaec480e83c08,
   0x64c994915c8820, 0x65af436964780f, 0x2ec619a89220, 0x606f0599f4b20f,
   0x6a30374278bc1e, 0x5eaa6491d4900f, 0xc95668a301503e17, 0x32974a992408]

def area0 : Nat := 0x3cc8b1a05a4f7725b2ffe2c200000000868b5f820c3c84250b1aa6923798da20a4a4b6942c0000000000937800037beff3

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6a72e81bd1760b, 0x67caf481643c0f, 0x6790579ae9668a, 0x65b057a1e0ae0b,
   0x5d8aa491442c11, 0x6a0e86fa489020, 0x5cee2532489008, 0x68b1c79a4c6210,
   0x5f6ea742409210, 0x66ef5762488820, 0x66cf33515c4004, 0x65cf3579e8b01e]

def area1 : Nat := 0x7bc018a16b10dc06d10690ea800000000900fa40000ff9cfe8a630cc82170cd43ca2fcdbd00000001050092200c82170c9

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x65b25741e83e1e, 0x66c933e95c6619, 0x5d0a8482209210, 0x5e8e2579e89e0b,
   0x68d25692ecf424, 0x60af45d9d8bc0b, 0xc9a2af3629f4200b, 0xbd5a288409106004,
   0x33e8aa6cb230, 0x30d76248a210, 0x67d254f164300f, 0x67cf45d9303c0f]

def area2 : Nat := 0x1c9200cc4e714c0000010594400000410500000000448210c45942884b3da9a086197d0124000401829b05a1011084db0d

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x5eaf33c15c400f, 0x5e0933e95c3c08, 0x67d1e82abcb20f, 0x5eaf362a6cae25,
   0x5eae865a487420, 0x688a649124180b, 0x65b057a2c0500b, 0x65d067a2ece61e,
   0x65d2282bd15e27, 0x66b187a2ccf41e]

def area3 : Nat := 0x53420084059040845c0128018000000a000418b00e80080010020808401000030a44307084860000000071740004014008

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨3,1,4⟩ true 1 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨3,1,4⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F1831

namespace Seven.GateStar.Bank

theorem r013314544 : AllLabels ⟨0,1,3⟩ ⟨3,1,4⟩ ⟨5,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs314F.fits Hubs544F.fits Hubs013N.sound Hubs314F.sound Hubs544F.sound true 1 Joint.F1831.selected Joint.F1831.complete

end Seven.GateStar.Bank
