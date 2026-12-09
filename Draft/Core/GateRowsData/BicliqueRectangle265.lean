module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs123FSound
public import Draft.Core.GateRowsData.Hubs510FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F265

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs123F.chart Hubs510F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x151a28e230, 0x1a9519b830, 0x18e3f4c228, 0xbb14651,
   0x1aacd8c461, 0x17e9c88a30, 0x16ab0ca22d, 0x18b3714492,
   0x1a3389b828, 0xd591410, 0x1a34754632, 0x151a14b630]

def area0 : Nat := 0xfffafbffe69fffff3f7ab34fef9fbf3d51a36fef9ffffcdbb1eed7bf7e8d19a7f45ffbfe675bf5e6fd9dfefddbf5e8dd3b7eecfbffe6ddbf7efcfff37ecfbffefd5df353f7cfff9efcfdffe7fffe6fde3b56b16b14effffbffff987ffffcfdeacd3f9e5ffc7d6ec49fbf33fff366e79b1efdf8346017db7fcff8ac6ff7fbf6fffff26746ab36ee7fbbfbffd916fdfbd3ffcdfb3afefbf575cd6fdfbffefffbf7ff9ffff9bf72e5cb9728509

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x182b906430, 0x19d3911449, 0x176274e461, 0x1a74661aa3,
   0xd5a2a59, 0x1a31c47228, 0xc55e862, 0x17228d0628,
   0x1a02ad1461, 0x18ab399859, 0xc14a228]

def area1 : Nat := 0x9f2e7cbdebc4099f3e58d9b2a5c8d6360ef1e267829f180009f06784de2e4cd8fbc66fff1e448912a44e9d3e7ef1cbd78e0102889a66e5c804001ca01226c9de377af92023cd00347c7852e54b87ba709923e68f1a02ddbbd2e5db3f6eccb9642dc8962e7cb8b04589970efc6845e583160eddb936e981052afc1bb76cd9b377dcb102c50912288c0aa26b9b9776fd3376efd9972e58b972e4cbd7ec553b7aa14bb72e9db9766cd38746997

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,2,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,2,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F265

namespace Seven.GateStar.Bank

theorem r001123510 : AllLabels ⟨0,0,1⟩ ⟨1,2,3⟩ ⟨5,1,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs123F.fits Hubs510F.fits Hubs001N.sound Hubs123F.sound Hubs510F.sound true 1 Joint.F265.selected Joint.F265.complete

end Seven.GateStar.Bank
