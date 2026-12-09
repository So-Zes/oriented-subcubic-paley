module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs124FSound
public import Draft.Core.GateRowsData.Hubs140FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F337

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs140F.chart Hubs124F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6ab19671c4c845, 0x6750173b59528e, 0x610f96b2b8d64e, 0xd49f2a43b9ac1400,
   0xc721edd601c44410, 0x674e360a80f832, 0x67ee9521902e0c, 0x695398b3c4c83e,
   0x651166ca884c07, 0x6a516641548c23, 0x6a7527b38cf83e, 0x675288b3ad288e]

def area0 : Nat := 0x9d7600800078ef6090e46f3fc00000018252dfa043f1ff06f1148000c07d01c0001c56a6d410440780007958000a2d5617

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xb2172b8401f08011, 0x651166b1608e0a, 0x6ab1b7e258d646, 0xce9f4f97939d6483,
   0xcfe0c873b1b8b837, 0x673338b3c4c829, 0x6750b74b3d065a, 0x640e23b1d49406,
   0x6830178a288003, 0xccdc4d63c9545407, 0xd21f4e7722a51c2a, 0xd3dc4c054970400c]

def area1 : Nat := 0x93a0060d6e800a09f0cd00000278000831c0000430f7e1148022874a80f210e19b0a691008c6c000f7fc0921148860

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xc3a02f263ad4f20c, 0x5708d400f03e05, 0x61ee3551d4b43b, 0x638e6712b9180c,
   0x68ec83c16c8a0a, 0x666e757251042f, 0xcfe0d01439705a03, 0xc6dc4c8321648a2a,
   0xc81cadd6aad50e67, 0x62908642fcb41a, 0x602b8468c84822, 0x69120641285c11]

def area2 : Nat := 0x800960218008153400006a0097000044900000a6800020001260ce0a7830057635d0433e1904e65200112f08221be

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x5ece2451c47814, 0x67f2075248e206, 0x674e36bae4f83c, 0x6aae771a6ce446,
   0xc716a9d439d4b803, 0xcfdf4e45f9543411, 0xce5e2a9469904404]

def area3 : Nat := 0x30000010040c0000000000004110200000908400000000c0448000002505a6100c0000420000827c42200000004480000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F337

namespace Seven.GateStar.Bank

theorem r001140124 : AllLabels ⟨0,0,1⟩ ⟨1,4,0⟩ ⟨1,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs140F.fits Hubs124F.fits Hubs001N.sound Hubs140F.sound Hubs124F.sound true 0 Joint.F337.selected Joint.F337.complete

end Seven.GateStar.Bank
