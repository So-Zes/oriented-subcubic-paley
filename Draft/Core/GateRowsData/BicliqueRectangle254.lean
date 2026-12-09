module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs123FSound
public import Draft.Core.GateRowsData.Hubs234FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F254

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs123F.chart Hubs234F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a9519e88a, 0x154a8cf461, 0x18dbf5d892, 0xc14a228,
   0x1518e44420, 0x1aacda2a92, 0xb717661, 0x18cc55e854,
   0x1a7494c051, 0x1389888a20, 0x1a31047030, 0x1ab2282001]

def area0 : Nat := 0x7eecfaf5ebd98b963648a346c069da357edd81b5bfdedfdeb1aec785febf58dd3bf79fffad53b17e3ce9fe3efcfda7f7ef01afe6b6fe757bf66fdfbf7ef7bb5ebf7aff62c08fd2274ed1efc7af1e0d5a3167c6af3e8ffdb3e3c7ef2f2c7cf1624d1f9fa77855eb7487d6dffb7f7fe59b1e04f8f06061cdd66ffe8157e5ffbffffcfb23c69f1e243ebfffdbfbff6ed91f76fdfb9f6c78f173c9cb9f3ffc6fffc79f1e14783162c59f0a3cf97

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xc9a2af4, 0x1a9b0c4011, 0x18ea8cf464, 0xbb14651,
   0x16e1e8c228, 0xc15e808, 0x18eb704002, 0x18e3f5b859,
   0xd1a4a49, 0x1973511411, 0x17ab888230, 0x1aa4d9e89b]

def area1 : Nat := 0x3e29f8d68b8bdbbf5e357be18cd1df3c0171c3410f1fbcd0e180f59bdf4c00e05445aefe82fccad58b8fbf469c78f1ab8e120848b546c0000400942244070326053bf406efd5ae3efedb6635cf00f831d05fc7ff7e02d9dbf2fc08bfeffdf9f5ef8fb76ffcf92546885722fce34bb483866f5dbf4207db172ed8bff32fdefe17fdbb7be3cebe3addab72e5db56ac50a358893b101c989966ec99bb76f85bf7ed98f77fdd8b9ed7df975c909

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xc95b820, 0x17abd03000, 0xa8d0428, 0xbb12449,
   0x17eb518610, 0x17638d4662, 0x1a0414a204]

def area2 : Nat := 0x9e24181de0e5c33e48580004e5deb73e7c9360658a8708009970c0823e0c00501040410b040972606081b72ef931e7e4929f225c3961e5cb87061cb07242910201a850048b12000011696789849e0ed81122a18000245835004002068dc8246a21274001581120c3010245c9172ec1010201983400c0117207b8006a5581100b7a0720d1b90698280060408500000000402100064c180221c02a70e800884b810056004020e040800200001

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,2,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,2,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F254

namespace Seven.GateStar.Bank

theorem r001123234 : AllLabels ⟨0,0,1⟩ ⟨1,2,3⟩ ⟨2,3,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs123F.fits Hubs234F.fits Hubs001N.sound Hubs123F.sound Hubs234F.sound true 1 Joint.F254.selected Joint.F254.complete

end Seven.GateStar.Bank
