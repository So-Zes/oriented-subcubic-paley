module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs045FSound
public import Draft.Core.GateRowsData.Hubs150FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F144

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs045F.chart Hubs150F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1999e46417, 0x18ea58e639, 0x1591e4762e, 0xbe9ac2a,
   0x19d3e9be13, 0xb3d0e5c, 0xcb0d615, 0x19d1e4aa17,
   0x1521e46402, 0xa589c23, 0x1a0c58de5c, 0xa909c07]

def area0 : Nat := 0xb3fffa3dffcfdfffffefffe7c4ebf69d3f75fffbff11fe402b77efcebb69d1dfffd6bf5ffeffaac03f8a275fffffffffea5fafdaf5fff7db377c410b46efffff3f7bfd15d6fd0a9c60d97ff987df6cb5bebfdcfffe14c8d7e0178d3e68fffb83ceff57fd5ef4603fb376c1da7008cd7f7ff8fda7e03fff5a356ff161cd4f0028d80d1a670199b91fada917afdfedddb767dc9b35fffce1a7fd401bbe6af5e3458f773d58a3ecddfd76bceef

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x16ea608001, 0x19d4051c3a, 0xd3de49d, 0x179274aa24,
   0x1a43758240, 0x1ab3e9c83d, 0xc05ac1c, 0x196275100d,
   0x1759905404, 0x196459cc2a, 0x18435c8e23, 0x17db3d0e04]

def area1 : Nat := 0xbe0031f756c0520102bd5bf5bfe3b5bff68ff3cd8077ebf83d00b9e3e7cf8ff01fe7a81803e00f1fcf7fffa2153afe79fbde8f86bd1b347c00c3ddff757f80de7dfdff0f404dfe32357848e57f574c58f3618fdabe0e7af47bffb3df34080bf12995f99f1ebfffff80768ddf3e78d40e00afaddeb34280fedc03f013c03bef5fbe88c8e9efffff62346af7a3de01b00635fb97da1006f4a21ecddf87fffaffc12fe6afdf70f3dda3ff8f9ef

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1641ac8e41, 0x17d391722e, 0xd20d60e, 0x194a00b802,
   0x19d3c93a68, 0xc598079, 0xc754847, 0x175a59124e,
   0x1a7be96436, 0x1a433d482e, 0x1922747a32]

def area2 : Nat := 0xc374edf5003f805d833464a7c45ef403f00f5edabd7bfdbeb80000009800076015405400d3077ffb80348503150457807a56d1ebdd6d3db02c74014244201db2026083f5b76edc5939f5179546dc019637af73bb63bc000000102201dfbd7014eddf6c01a002200bd9f77407fffe6df1fe028fff6b982200b1742359cf80df7bfd7e75c053f7fc67a4001eaac74fddf01c7cb316415807ebb5de8d58066dd1dfc67e037ba3fd7ad1014ecd1

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,4,5⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,4,5⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F144

namespace Seven.GateStar.Bank

theorem r001045150 : AllLabels ⟨0,0,1⟩ ⟨0,4,5⟩ ⟨1,5,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs045F.fits Hubs150F.fits Hubs001N.sound Hubs045F.sound Hubs150F.sound true 2 Joint.F144.selected Joint.F144.complete

end Seven.GateStar.Bank
