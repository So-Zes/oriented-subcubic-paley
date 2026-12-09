module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs054FSound
public import Draft.Core.GateRowsData.Hubs240FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F207

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs054F.chart Hubs240F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1833a50622, 0x183b9d0645, 0x1a04810e4a, 0x197be4a80c,
   0x19948de2b8, 0x1772510661, 0x197b391845, 0x19fc810645,
   0x183a511c2f, 0x195254f811, 0x197be48e1b, 0x178a8c8a0c]

def area0 : Nat := 0xdffe4ba55f67fd94f87fbdb6d6fbf7fdd7ee7ffeeffdffdfff7ffdfb75f79fff4ff57b427c77ff5edd7d7df6f7ffdff77f9ff649b75fffdf3dfce7f33dc75d95ac5153dbce4e9daccd71df482974fd92f785d75f5df69fa07f21b7a5ae125a7f89eaaffcfff96fcdffbfde73a3ff69fe37de5bf27fecff96fedff27fc1baa6fc9ee843c19f27f819c92ee5bf073218f12de4bb2ffc7ffa6dcfeb1ebeffbb7ec9ff2feadbf37fefdfbffefff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x16ea0cb41a, 0x1944051411, 0x197b59180c, 0x1a3bc12827,
   0x1993a51a45, 0x18b338aa14, 0x19520c8c11, 0x17eb38f822,
   0x19fbc50e30, 0x197be56058, 0x19d3c9060a, 0x183ac0d661]

def area1 : Nat := 0xfdaeff5c7dfe63a6d7f72fdc77ebdfff12bd7be76d4b7d77d37d0dfca6ea52fb4bc9f294f77ffbeffffffffcdf757dbefd93f0090c37949512d04b4929c3f789be1b78f723fd88881b67ff57fb7beb7ef1ff14ffffbce4d3bfcc1038accb40a38eeb000000000448212288003228996457f4d3937f0db34655df5129043932ecc38331c08433f076d7ffcdb41d2dfdc4e7d7ff4d017ae16d07681d2138e57dcffc7ffcdbf3ffccf76a3cbbb

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1a4230780a, 0x19fbd9a811, 0x14a9681801, 0x17cb714822,
   0x17cb9d3a8a, 0x19d1f06404, 0x190254a222, 0x1943391454,
   0x197c1d2878]

def area2 : Nat := 0xdf3ebbfaeef2bfbdff7ffc22750fdde539bce6f72c1beb649bdff9fba4de083afff7fe86f631ceda7935c526b7f8d273756d9b37fedd502ac49c37a0d710090ee93190fe83ae4e39009000c02344bc00844940024004ed7d0b34ff836bcefb32c6d353574bdd3ff4fed3b34ff12c5cf742d000002c0ce7310c02173fccf253c14db731dcff233dcff03094f05349ce453fc8c2126f4bed3fe4bed1b20ca1b64000000000000000000000000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,5,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,5,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F207

namespace Seven.GateStar.Bank

theorem r001054240 : AllLabels ⟨0,0,1⟩ ⟨0,5,4⟩ ⟨2,4,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs054F.fits Hubs240F.fits Hubs001N.sound Hubs054F.sound Hubs240F.sound true 2 Joint.F207.selected Joint.F207.complete

end Seven.GateStar.Bank
