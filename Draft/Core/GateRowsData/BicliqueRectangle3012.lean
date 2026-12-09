module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs124FSound
public import Draft.Core.GateRowsData.Hubs133NSound
public import Draft.Core.GateRowsData.Hubs344FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3012

def table : Masks.Tables := Masks.Tables.stored Hubs133N.chart Hubs344F.chart Hubs124F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x67af8720fc660a, 0x656cb62adce421, 0x65116751c8c243, 0x5d4de5aa449800,
   0xcc5d4963f930943a, 0x6572474b3d6243, 0x646993f1987214, 0x67f20652e0d240,
   0x67f20692e10036, 0x68cdb469c8b40a, 0x656ff5baacee43, 0x674fa70a74fe54]

def area0 : Nat := 0xf4bf75d0003e732da0b684209f79bdad6d3edb710df28ff7f28380005024520022a58b000158b96ac1a2222848b643c20a

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x657005c2914277, 0x67af1431442803, 0xc8a02953b9ac8631, 0x67f2067ae0ca4d,
   0x5c6dd489a8b406, 0x61edd4a9707e21, 0x6ad3f80ae09a40, 0xd4a62d53f9acbc4c,
   0xd06552466a90fe78, 0x664ea489789800, 0x5fae9721f0be14, 0x664ab4c9f8942d]

def area1 : Nat := 0x82da00002fa24831210be82da0108bfa448e121000804041ca8430000c004000122c0000406001c144148022c181

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x69ef66eb2d0e14, 0x680f15b8f82804, 0x6671b6ead51a10, 0x6a93a8b3352877,
   0x69d1c66a58ee61, 0x654f15b9d47c08, 0xcb202b1432088639, 0xca202ea5ca34d443,
   0xd2248cd4a244a24a, 0x5c6dd5aa44b415, 0x6591677274e843, 0x5d4d43e1707c05]

def area2 : Nat := 0x7a8c28804a02084121ae87b840000da80000da02880000410060829e0640000000210a0e3023214c24181080410

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x654c0439f8b80a, 0x691429fbe1dca2, 0x6892080bf13254, 0x67af6789a83814,
   0x646d44a9684207, 0x5a8bc441f0be0a, 0x67af6719d4b410, 0x646e34a9f07c20,
   0x691407b3b92254, 0x65916772a51443, 0xcc5f4db66290fe72, 0xcae2cea69ac4863c]

def area3 : Nat := 0x23009a20400104c004000040390b0610000020010000009e00348201000280930806100000c3188206380b440000000a01

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0xcea28cf66af12243, 0xd35ecdb2e0e44207, 0xd1a0c852e16c520a, 0xd21eccd622a94c54]

def area4 : Nat := 0x100800000040000000000000000000000001080000000000000000000480000000000000001200000420

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,3,3⟩ ⟨3,4,4⟩ true 2 &&& exteriorArea = Palette.area ⟨1,3,3⟩ ⟨3,4,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F3012

namespace Seven.GateStar.Bank

theorem r133344124 : AllLabels ⟨1,3,3⟩ ⟨3,4,4⟩ ⟨1,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs133N.fits Hubs344F.fits Hubs124F.fits Hubs133N.sound Hubs344F.sound Hubs124F.sound true 2 Joint.F3012.selected Joint.F3012.complete

end Seven.GateStar.Bank
