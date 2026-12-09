module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs314FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1821

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs314F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x34e551c03e18, 0x1752a4ec3c, 0x1a91c47c27, 0x326552487e20,
   0x17630c9210, 0x33e7a2ec781f, 0x319570e0260f, 0x1a9394e24c,
   0x18e388ea16, 0x1aa469c00d, 0x171aa4b002, 0x355731e89e17]

def area0 : Nat := 0x177618b773fdafaefcffb86ea7bb76bcda3431208a16355ff27397db777ccafae7cfbb04267bb2218ca3535179f273ddfe

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1aa4647005, 0x305598e01e0d, 0x3367530cea38, 0x31e551c0300a,
   0x3268cb459a4a, 0x191b895075, 0x31c711d4b60f, 0x18e3c0ea01,
   0x1aabe15c3a, 0x1a8aa8e01f, 0x1a838d523c, 0x182b8d523e]

def area1 : Nat := 0x35886b00420000543096833d150c886194cb4aef7312c2218d4b4a9254305b6d4bc000322d50eda7110c34a8210d4967be

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x319618e05013, 0x35486b80600d, 0x35271a4cf028, 0x2e2619e87013,
   0x2f3571c00a03, 0x33e92a8cb216]

def area2 : Nat := 0x8000240e90c8202080e61240c00049049213084240a40800000102406d8482820a0f6100000006d848bd30842400000009

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨3,1,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨3,1,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1821

namespace Seven.GateStar.Bank

theorem r013314111 : AllLabels ⟨0,1,3⟩ ⟨3,1,4⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs314F.fits Hubs111F.fits Hubs013N.sound Hubs314F.sound Hubs111F.sound true 2 Joint.F1821.selected Joint.F1821.complete

end Seven.GateStar.Bank
