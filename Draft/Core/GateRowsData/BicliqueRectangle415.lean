module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs150FSound
public import Draft.Core.GateRowsData.Hubs243FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F415

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs150F.chart Hubs243F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1ab3f4b239, 0x1ab475d808, 0x179390e449, 0x1a3474ca39,
   0x1ab2ad2420, 0x17eb295672, 0x1763915610, 0x1ab3914636,
   0x1721c89208, 0x1ab1882000, 0x18ea8cf472, 0x1a2bd19472]

def area0 : Nat := 0xebf7f7ffbfbf9a7feff7ffdfff7bf536fdff9fb3779fbbf7ffffffebffff773fffffffbf7feffff8ffffd7eb9ff0003fffd7ec00e85fe7fecfaf5feffbfbfffdffff7fe2147bffe747bfffffffffffefefdfff7ffdffafcfdfbefefe69ffbfdfff7ffdffd5dbf7fe7ebdde7eefdffffbffaffffddcfffffffefdffbf7fe3ffff5fae7fc000ffff5ff017e17f9ffa32391fbfefeffff7fffdff8851efff9d1efffffdfbffffbfbf7ffdfff7f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1761e4e439, 0x1ab37166ab, 0x18aaad267a, 0x176388e408,
   0x18eaac9210, 0x1973a96664, 0xc55e872, 0xc746210,
   0x182b907220, 0x18ebd04005, 0xc75a892, 0x19b475ea59]

def area1 : Nat := 0xe80301a01ffb7e56ba8effff7fbb3fe5df8be8ddeefcef7e3be8d7a7463405d01bff80ffaa7a9fff75fffb7d5ff47ffc7dfe00fc1000237775a3fbbdf0ae805e6805b01f807ffe27feb52e407a36a3ff7769ada3a38fa46c1dfe7fedfdd3e6024d7fff3cfbffffffcfffbafdfdfdef807fe4cefec3627faf13ffb1e6ffb913fff9f13ffdbbf7fffc63f3ee0dedc406800037c25a01fc101feeff77fe889ffffac63ffffff7f7ffa6fff7ff6

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xaccb210, 0xbb14651]

def area2 : Nat := 0x3a0001fc07ffe080000000003100000000280000003700ddb8080003400600000009c023460000055015e8800003600adc400001b806edc00000f2028f1000000000000000002300ad5c000000000000000000000000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,5,0⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,5,0⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F415

namespace Seven.GateStar.Bank

theorem r001150243 : AllLabels ⟨0,0,1⟩ ⟨1,5,0⟩ ⟨2,4,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs150F.fits Hubs243F.fits Hubs001N.sound Hubs150F.sound Hubs243F.sound true 0 Joint.F415.selected Joint.F415.complete

end Seven.GateStar.Bank
