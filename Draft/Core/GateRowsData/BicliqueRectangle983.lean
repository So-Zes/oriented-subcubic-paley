module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs120FSound
public import Draft.Core.GateRowsData.Hubs132FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F983

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs120F.chart Hubs132F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x16fa41104f, 0x188a984e0e, 0x17934cda2c, 0x1611a06427,
   0x1a2c75a62a, 0x1a6359921e, 0x1a121cda44, 0x1a53458257,
   0x1a2b8d0e60, 0x159299104f, 0x1862a89c27, 0x17d9405427]

def area0 : Nat := 0x9f7c7cf9c2118fdffe3d7ba3c7ebfffefbfbf3e3dfbf7eff71f3e7fffebc38f963fdcfbe5c5ef7efe7dbfe3d7ffff7ff8fdf2cfffbe7db8e197eb01bf785cf07effab063e10f1f3e08793afdfbb523d8d2a34686020e3cf9e3c58b9f3e7ce1b2a54b9f3e78f1f3c7cb9f3e5cf9d3e7cf9e3e7cf9f2e5cf9e3e7cf9f2e74f052a7cf9f3c74f973e5cf9f3c7cf9f3e7ce9f2a54b9f3e7cf9f3e7cf9f3a78a953e5cb022c5ca172e7cf0f2c5cf

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1a7b4cc03a, 0x1812785823, 0x1863051071, 0x19aa984e15,
   0x1a5391922c, 0x19ac453a3b, 0x1611acd00f, 0x1863090227,
   0x19d4445804, 0x16ab25125d, 0x188b4c580b, 0x1863050268]

def area1 : Nat := 0x767438a7afd71f7ea958f7c3cd3b3e6dfbf3efd522567d50f3eeddbb7eecf9f324cd397e78c13100163b307ddb376ddd9d34ec89a346cd9f76ad5bf767cc193268e993660e081430d0a34cc72b7efc3265c0d11f7c205a95aec22545af7bd56efe8d00b57fb77e7fa30003dd1f3ed5831aa544cd70c028f603cfbf7adfb9dbef5805ab54a918340000144851a3ec19d33e6fea002142a000116bd6f7defffefdef5eedfd97ea50285201000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1699549e27]

def area2 : Nat := 0x8000004c1000000002265c197064810200000930644196060c100000cb01064c997065c1012404a972e0cb832408196020c9932e080000000000025898304000132e08292025cb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨1,2,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨1,2,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F983

namespace Seven.GateStar.Bank

theorem r004120132 : AllLabels ⟨0,0,4⟩ ⟨1,2,0⟩ ⟨1,3,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs120F.fits Hubs132F.fits Hubs004N.sound Hubs120F.sound Hubs132F.sound true 1 Joint.F983.selected Joint.F983.complete

end Seven.GateStar.Bank
