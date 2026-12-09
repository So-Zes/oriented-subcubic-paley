module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs141FSound
public import Draft.Core.GateRowsData.Hubs453FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2507

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs453F.chart Hubs141F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x30167320c830, 0x34864290c825, 0x34b6426ca432, 0x3016b2f84a18,
   0x336871b0c832, 0x348871ac5628, 0x30d6422cbc52, 0x34f643010a62,
   0x3336b21cd65c, 0x347641acd418, 0x34680b506008, 0x34f87b658832]

def area0 : Nat := 0x183f049c7cfffcfeb6b9fde800000018007fcf7fffff007f0002800000207f9f7befcff7ffedf7bf6acdfef57abee6fd27fbbde7fa03ffbddfeffe343bfddfffa575fffffdedff7f5fffab57ffcffbfffbef7fdfffc060fc1271f3fff3847eeff8000000006001ff7dfffffd21fe780fe03fbe81fe7fefffffdfffb7ffffffc07fd5d8fffff03feeebdffd1ffff77ffbfff80ff77ffef7ffffffffbffffe7ffeacffbfffefffefffff7fff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x30f601aca643, 0x348791905415, 0x30152190642b, 0x3366ea28c249,
   0x164291005c, 0x348873213664, 0x1a7be9ac15, 0x2dd43938501a,
   0x34e6ea74d62d, 0x1642750e5c, 0x348419906418, 0x34f521a82a0c]

def area1 : Nat := 0xff9bf7cbbbfe7fffcdeffddfd5efffe472e01a8101017ffee0000000000006bffcc06e009b5dfeff67ff97feff37b665bbd7fbffddff937cbddfedff763ff7fff7eefd9ffff7fbfdf26ffffffcffbee6bedffeffdffc065fdc0000fbbbffd017bfb7dfbfff91cb9fcfbd6805efe02380f40003401afff7017bba1d7dc0000c03fefdff805afeff7ffffe6f7fefbef1c017bfffd7dffb98dd7cebdff544effff7fffdc277f7fbfbdfc11baf7

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x3016430d3687, 0x1a4290d623, 0x2ff6b3506430, 0x3086eb590e4e,
   0x34b6e3306420]

def area2 : Nat := 0xea3bf5629bbe00000000000000000000000019ffca7a5376ef7fcd142a0000001da7c90003a80e0608ecfad2ea02c26743ebbf5461bb837fdbe0e158991a0efdfae46c9d66940807615ee3bd162b3aa613a70281ddac00e341000000a8000d000057520007900008c6ff29e940003dff3450a80012c000b2000570000000000006bba03c80005deef15f4200a33f6f8fa540579638c5d0002a8a9a42600015dd8e15f4a8022a0e88d200055

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,5,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,5,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2507

namespace Seven.GateStar.Bank

theorem r034453141 : AllLabels ⟨0,3,4⟩ ⟨4,5,3⟩ ⟨1,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs453F.fits Hubs141F.fits Hubs034N.sound Hubs453F.sound Hubs141F.sound true 0 Joint.F2507.selected Joint.F2507.complete

end Seven.GateStar.Bank
