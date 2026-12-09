module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs141FSound
public import Draft.Core.GateRowsData.Hubs143FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F812

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs143F.chart Hubs141F.chart
abbrev Covered := Masks.Cover ⟨7,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3508d3d1ca74, 0x356641c87000, 0x54e5f1e8a45018, 0x3538d3952474,
   0x2ac451705206, 0x3016c1c46417, 0x3488eb907800, 0x2ab391446e28,
   0x3568eb6d889b, 0x2e6541cc4002, 0x31256228ec30, 0x353934795a04]

def area0 : Nat := 0x4007409e02d001618d041c027009410400071cc000c0240000000000000000000000000000000000000000000000000000925ac3b7b5effff3ffdf37ffb80d658cbeaf1cee7b3b786ddbbca64b1900b6a2ba8ff32fa80082488bea104665b2b88000ffdff7bff7dff77ddff5bfde711de52ea7b75cee5bfff45b4268c9200002963e6bedd3278f80d21008c3b4c48430688120

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3548b390e439, 0x2e5559a0c861, 0x3549c461464e, 0x301641b0ca30,
   0x2d45729c7a2a, 0x34670a90ea29, 0x344a1b751439, 0x3468f2b54e6c,
   0x31751a28cc23, 0x2cc561909c29, 0x31d52a2c6405, 0x31a561843403]

def area1 : Nat := 0x16d85b60008000000018600000000000000000018600005b6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009eff7fe9aeec22bcab3cf900c70a8a68c2253d4186904e7be00000000000c22348800000001000000c2200000000000000000460908238cf2089cef6fb4e21631c1002089bed000200996f16d94fb6c2a7cddfff3da1f355dd4d2273dcb6894a209d

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x3507eb59549c, 0x33a80aace431, 0x3467f3947c18, 0x33a722a8e439,
   0x3537eb995a3a, 0x3538eab87602, 0x2c8521987a29, 0x31972274e439,
   0x31d71aace415, 0x356722ac7c2a, 0x3518d390ea02, 0x346439a87c2a]

def area2 : Nat := 0x41019604305a616d608487625bf000000004100000430092eb78000a26ded643402505b18000cb7c6d4094025022498d6000019604301000002000066219f00000000000000043000067580002259cd60550004133000000006d40d5000026798d60800000000029640002500b080004b5c00000002500000000880419e04b13dec13e2d10f6a19fdbdd24c49102dc0431842cf302da82bc6fed7f42d5c9224bbd3bc2084d102dc04312d6

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x3488bb650e3b, 0x3487eb8c741a, 0x31a72a70d419, 0x3388d1847618,
   0x31d721c06400, 0x31a8b28c7203, 0x3156c310c82b, 0x2fd721c86026,
   0x3538f28ce83d, 0x337809987c00, 0x3478ba712418, 0x35180aa8e830]

def area3 : Nat := 0x901ef2090108458512027ff0000000108400002000000000010224009000000b00240000000009000800900000000000000000000000000000000000000000000000000000000044b00901ef38d616bd5cd12027ff000108655b40004220000800000014b20005084505100252f0003421908400000000008020090224009040000b0024000000034b18ae009000000004bb3efc32e58f623982f8537447900018f68bb32dc5be4c20

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x2e4518f4582a, 0x32c8ea8c7223, 0x31a6e9844018, 0x3558eb910e00,
   0x3558f2acec04, 0x2d953a14a228, 0x337809c86429, 0x3486427c722d,
   0x350732950a28, 0x3507f374c231]

def area4 : Nat := 0x2580b4009000000000fe02d0000000000002d80000000a0580001000000308800020000000002c2300000010000000b0d8400124058639c90c57b6c000531ec2310c10c31ff800021000000100040000c04021000000000842000000021000009c546581f5269112521038fec2d4940c00000002d8124821021010400100460908d44121000005106c6390854412100000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨1,4,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨1,4,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F812

namespace Seven.GateStar.Bank

theorem r002143141 : AllLabels ⟨0,0,2⟩ ⟨1,4,3⟩ ⟨1,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs143F.fits Hubs141F.fits Hubs002N.sound Hubs143F.sound Hubs141F.sound false 2 Joint.F812.selected Joint.F812.complete

end Seven.GateStar.Bank
