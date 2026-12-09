module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs054FSound
public import Draft.Core.GateRowsData.Hubs210FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F952

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs054F.chart Hubs210F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd19faa3, 0x1ab3554035, 0x19cc74c653, 0xd59c8ab,
   0xbc51439, 0xc755672, 0x16a2706213, 0xca21a39,
   0x157250d400, 0xb90f861, 0xd39c894, 0xb70e45a]

def area0 : Nat := 0x37dbffff7ffcfed3dddf6d2973fecfeb4fefbfb6fe5bd92d96b5fbfbe6fb2ddcf9d397cf77efffbfbefe7bfb6ffd3ffce35bde6b6aad83be5fda6d38aa9de537ddb39befcfd7bf49f63afe9beed3fcdfcdbff5ff0fa5d6f56f1df5ddb5dbf7dfddfd7dfdb7e7fd96db7f7df977f7ff5fffff19fff7ffffeeffbdff7f7e7bf3dff6ff77fdff77bfff7baee7b7ddbbfb7fbeeebb76d5d737ef7fef7f5ffd77fdff6dfde75bffdafef7df7ffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x17fb19566e, 0xb915639, 0x1619c84214, 0xd5a3a9b,
   0x19c474c40e, 0x131988a21a, 0x1a74554617, 0x18aa6c280a,
   0xcc988ab, 0x19b4741403, 0x1519746421, 0x18e98c7203]

def area1 : Nat := 0xeff67fe9efbdfbbefe3aaa6bedefbfea2dbeffe96bbfeed6bbde2d3dafd692ba4b4dffa5a4ffe6ff9bece7bebefbffd960ad22fbba98ab2aa28ed2bb5b6cff37dacf9335edff273a9ebffffafffff5fff3ff8afe738e7df9eee73fbfeefffb6cef6f05326fe9e7a29a19622fa0db0d6cb4e6f3db4ba92d3400b6c3180d3439c0d22b09c4a0390674fbffed2fbcbef3dbdaef7519c26631de252a908e423998c2008ae829000000800820040

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1a32acc817, 0xd58e439, 0xbf5c814, 0x13e1445a03,
   0x18ab0cf204, 0x1a73193605, 0xc75c872, 0x1789a80400,
   0x1a2370c207, 0x172274c20d, 0x1869c89c24, 0x18aaac2803]

def area2 : Nat := 0x1ff07fcfff4ffcbffe2d97bf079a0a6b39d6b7d7bc5965298e10ccbc0275cfeb3ff8076313fff8a796dc7bfbeff6b38edfa01e1fbd6771cf6333cdbc594dfe1feb79dce7d79e6ffd7ff3fd8ebedfe7dfeef9bedf9ae45b416d05b400005b400000006f5bb3fcb6fbdee2bf23a6499840e016009e33f82f401b0097fda2879a679dfeb3dace902db6d4def3bfedfdb27cfe8b6a97d876886ca10010442419fe9ffd6de53f967fdbc56b6926c

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x151214722d, 0x1ab4749043, 0xd18e40a, 0x16e1b86201,
   0x1391445202, 0x1ab4350406, 0x199aac6215, 0x189311561a,
   0x1a718c7202, 0x1ab26c4203, 0x199370e40e, 0x172184621a]

def area3 : Nat := 0x6d25b5d4b419cb79c18416909f66ff69f8afba96cef7db7d337a43193c409ab39cc9613049e6f99ed65231ace72b189e62309ac22b40aea6f31ad76da865010012510120120104177947d90c6c6f4184c5361ca4497bedadfb33f8d6abfde9ffb7b8d36b7dcc7830cbdf624b8c37c5fb0dfed3e53b96fbb6df4f63198e634c988261818c635c275db9ed61db9f775db9ffa7b1de34985de44585df2e5b9de6b76a19ea13a53a92da28f97d

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x1944555627, 0xc74a200, 0x1723491a00, 0x16a0e45201,
   0x1ab3707201, 0x1619c86a02, 0x1ab418c403, 0x1a7390c604,
   0x17ca8c7216, 0x1ab3f5d616]

def area4 : Nat := 0xd3385b296d94f612d14f6cb6f0ce479309e82695b542590864b490864a5d00140154c75aed04053d269f5ae14d453585b44940210da487be065249318e4505d7fb49f52495941044401080002000000a400010400001cde041051490255a550d040179aeb68eb78bba7917ed3ede98a42981a4164b1bee6219109739e76dbd7eecb731fef7fdac000908c2401a2cc23908cc21194624d5d64f69080565179c4000000000000000000000000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

theorem complete : Covered (mask 1372) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) = mask 1372 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

end Seven.GateStar.Joint.F952

namespace Seven.GateStar.Bank

theorem r004054210 : AllLabels ⟨0,0,4⟩ ⟨0,5,4⟩ ⟨2,1,0⟩ :=
  Masks.labels Hubs004N.fits Hubs054F.fits Hubs210F.fits Hubs004N.sound Hubs054F.sound Hubs210F.sound Joint.F952.complete.read

end Seven.GateStar.Bank
