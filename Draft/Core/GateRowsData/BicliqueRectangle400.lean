module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs123FSound
public import Draft.Core.GateRowsData.Hubs143FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F400

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs143F.chart Hubs123F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a3254b42d, 0x1672311228, 0x18aab8e063, 0x17b3c5aea3,
   0x1518f05205, 0x173b688a18, 0x1a6c81c60d, 0x183ac12669,
   0x1a31c43403, 0x14a9648a2f, 0x31c581e0ea11, 0x185ba42208]

def area0 : Nat := 0x14a05aef67e57eb6ffdef956edbfb73e5ffb65e14f14e753fffbf7ffd6f67ae769efcbdf7d5b8bcaf74fc63ffdf57f4128

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x18cb88280c, 0x1a9419ecb7, 0x19d2dd223c, 0x171b65143e,
   0x17c0f04211, 0x19fafcea1f, 0x196bc10a14, 0x2f6551141a03,
   0x17eb885a06, 0x14c9c4440a, 0x194c8daab5, 0x18e244640d]

def area1 : Nat := 0x725e63f92be8df338e89baa7e4a7a27a01afa6c4b4221800056d44d6defd7ffb4b96d1f4ff65b02475af309f43d5efdddf

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x32f719dc7e3c]

def area2 : Nat := 0x948008080000209a00000008268000826800000000940000000000000000000000000000000000000000000000000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,4,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,4,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F400

namespace Seven.GateStar.Bank

theorem r001143123 : AllLabels ⟨0,0,1⟩ ⟨1,4,3⟩ ⟨1,2,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs143F.fits Hubs123F.fits Hubs001N.sound Hubs143F.sound Hubs123F.sound true 1 Joint.F400.selected Joint.F400.complete

end Seven.GateStar.Bank
