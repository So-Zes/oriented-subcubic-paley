module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs012NSound
public import Draft.Core.GateRowsData.Hubs150FSound
public import Draft.Core.GateRowsData.Hubs301FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1601

def table : Masks.Tables := Masks.Tables.stored Hubs012N.chart Hubs301F.chart Hubs150F.chart
abbrev Covered := Masks.Cover ⟨98,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x199c21e660, 0x19d238900d, 0x188bac400e, 0xbc8f255,
   0x1a0bd1d6c1, 0x1662648e1d, 0x18b3ad2013, 0x14b1e8840d,
   0x1842d16487, 0x199c252458, 0x196249002c, 0x19a2382007]

def area0 : Nat := 0x631bfff9efe7bef7fbfffffff8c616d679afffd8c6ff7bfff00027be9a6bffe16f3bdefffbfff16f27be9efbdfefb7bffee31a7bf9effffe77fbfff9efc0009efa7bf9ef85bceb7bbdeefbefff9efffff16d7ffffffdf79bfed651ffff50dd43f75ffffcb69db6ffffb28fefbfffdf79edbd651fdbf50dffffffffffcb690003f6df7bffdffffffffffbf75dfdbf50dfffffff7de7b6fdf7ffffd43fdaffffcb69bfac000bfac000c43ff7f

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1843cd6287, 0x17c3ad0412, 0x1679e49e1e, 0x1963d10813,
   0x1792e8f61c, 0x184ae43807, 0x17d3751c81, 0xc908e23,
   0x1a0abcbc07, 0x1961b48e0f, 0x1793bcd640, 0x199cc1bab2]

def area1 : Nat := 0x6da2b690002b69000000084258e663980008a6fbffebffbff739d8e6000229b8a6faff9a6dbee6fb8000efee109739fbff6fb9bee0002b698427eff739df6befbc000eda4000739df6b6fbbb698a6fbfb8e6e29b8e6df73bdcf3965b57fb7ffdfe730002e338e59651884adb7f9cdf73b08f7d74212c23bdcfe737fded6342116d5ffdfff7f9cd651b58d6515945084b08fe735b56c23d94d651f29ee33f9cd08425881947fdebf6afdbe73

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x193404b21c, 0x199bc94c0b, 0x1a43c92e96, 0x1862e51c7a,
   0x1843b16878, 0x198c91764b, 0x17ab308e23, 0x1a0a38460e,
   0x1922e4900d]

def area2 : Nat := 0x4413ca74611084f29ec23b08c00000011044411104000000000000004211184f49ec23000118400011840003da744100000002c2300000004212c23b08d0844211104421118444100004212c2344111844413d27b08f14d02096d3c53714ddf777dd5954000020808259556d35b5775d00016d1795f75dc53775ddd740000000c03f53fd4fc53775d02096d75b5f75d00016d55b540005b45655795fdcfdf777dd5b4d0810001655f53f7dd

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,2⟩ ⟨3,0,1⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,2⟩ ⟨3,0,1⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1601

namespace Seven.GateStar.Bank

theorem r012301150 : AllLabels ⟨0,1,2⟩ ⟨3,0,1⟩ ⟨1,5,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs012N.fits Hubs301F.fits Hubs150F.fits Hubs012N.sound Hubs301F.sound Hubs150F.sound false 2 Joint.F1601.selected Joint.F1601.complete

end Seven.GateStar.Bank
