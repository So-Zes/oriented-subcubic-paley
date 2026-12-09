module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs120FSound
public import Draft.Core.GateRowsData.Hubs231FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F987

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs120F.chart Hubs231F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a7b201403, 0x1993edbe94, 0x199411d443, 0x1601904205,
   0x194418ea4c, 0x19d3c50023, 0x1a5c3d0c14, 0x316669d8541e,
   0x19fba1beb8, 0x173a50b01f, 0x194374e601, 0x1903352027]

def area0 : Nat := 0xab448402b442123e3471f3efc43f3e7c33e1b5041cae56b97af468c8bf4dbdc7576fddff5eaffbb7afff3e2178d1c0850fa8a065f89fcbd1f364351fe0aedfbb6efd9bb500149970000abfeecebffc6922450a95a6ddf836ef993768c8d8000419307e65fbf424d47f7ffbb026e11df316039f370d5bf9b2cfffddcae7d663fbf00120402100a278f9d181031800000000000053ceddb67efcfe01dbb008d19fab7ff99fbf0d89346840b34

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x18b3c4da5a, 0x19ec3cfe0a, 0x158a74862a, 0x17ca750e7e,
   0x1833916a6b, 0x1991e0861e, 0x194458b83f, 0x19d3759694,
   0x1903250414, 0x1943e1c24c, 0x1669e0da46, 0x1994196a48]

def area1 : Nat := 0xdf25106549a040d62b0604cb002a568402015a6400c3a0069cd04060c599367c0830a1cf8758856030a1950258ac18000a008002100800610084061420336a579f566d6010000001300d420500c08256f92030684db5bcbf87422ac40a780893152c6087cb10bb603109c7ecd11e00241bb668150db78cdab77ede1bfe6ddfe9fc008366cd1ab1a65e0e46adfa08709dbbd528edbd6ed0bbf9b21541ca1f4a1804f95064080ce7fda9357e9

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1669fc8a07, 0x19935980b7, 0x194be56a88, 0x19fb44d00a,
   0x198bc52446, 0x18f250f840, 0x1639fc6a23, 0x1903352258,
   0x1a8bc55a23, 0x18736d8021, 0x19d39d2804, 0x195c19ac4e]

def area2 : Nat := 0xf9204b979e1a68d6055eb852042f5eed3bb3bf2c3dfb51c0068000006801a00ba34d8f9a75a236eddba3682178d468cd3f784049968c1a0000000000001a4d1a29fcd7b23dab76af180788d5bb6ecda689027cc8f126b838c1c135011a3468d18000fe023dfd93f757ef1fbf7ae0b7c68f1b74fdda41578da2feea462500010ad6e011e3689dbbd808f1f7efdd42b428d1a800de023c7d13b75231009008522bd68d5e31505573d2af1a002

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x195ba92874, 0x1739fc760e, 0x194418d260, 0x198b9d2803,
   0x18339c4e13, 0x1a2cc59ab5, 0x191c3d6a6b, 0x1823b1185a,
   0x19fc18d04e]

def area3 : Nat := 0x8402900000a1044a110210001225e5490800209bf6e48d90044942204601000016a900b148000000000000112844084000004a95200600024a110230080100000000000000000000000c89292042000224bdb963c50cf9b1774c08096ed8096e6c999b97248cb0744f1912680001606d0063e2820000000000000ba322140006e4bb202580a3266edc933280d8604000000410302cc98322004b9200d00a600a65c9506c4da6c98012c0410

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨1,2,0⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨1,2,0⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F987

namespace Seven.GateStar.Bank

theorem r004120231 : AllLabels ⟨0,0,4⟩ ⟨1,2,0⟩ ⟨2,3,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs120F.fits Hubs231F.fits Hubs004N.sound Hubs120F.sound Hubs231F.sound true 0 Joint.F987.selected Joint.F987.complete

end Seven.GateStar.Bank
