module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs250FSound
public import Draft.Core.GateRowsData.Hubs440FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F541

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs440F.chart Hubs250F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3528db8d5271, 0x2aa418f02e11, 0x3558db8c7805, 0x355712b8ea06,
   0x3548e1d47c06, 0x6973a8ec65c4be, 0x3548cb80e238, 0x347702a46a0c,
   0x34b91354ea3e, 0x31b571c47c03, 0x307552146a05, 0x3528e3895c3e]

def area0 : Nat := 0xa73f1efb5ecebf9b7d1af1effa7c77a2eda9fbf7cfbe7ff8fa32d1e7b1cce3b1ff55af3fabbfe77acff69fa9fc6b7bbf8b

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x31c6329ce022, 0x3558e2a4ea3c, 0x3528dc408018, 0x355711d4b405,
   0x35481b895403, 0x2fd711285a06, 0x352a13e96038, 0x2e35e1d4a04a,
   0x2ba592287805, 0x3544b1c0d61c, 0x6a8d467aa8e236, 0x3558db80e003]

def area1 : Nat := 0x108545563c85394d745702301dc371cdd351cb5435200943d94bc53427e853108480002754dd93cc0db794bc10d36dc505

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x354671c45c22, 0x2d55520c781a, 0x3336e1c42e03]

def area2 : Nat := 0x30cd0000094000000000010c40000094000209c800b0c5024b0cf0000094000000000010c4000209e024a09e825b0cf

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨4,4,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨4,4,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F541

namespace Seven.GateStar.Bank

theorem r001440250 : AllLabels ⟨0,0,1⟩ ⟨4,4,0⟩ ⟨2,5,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs440F.fits Hubs250F.fits Hubs001N.sound Hubs440F.sound Hubs250F.sound true 1 Joint.F541.selected Joint.F541.complete

end Seven.GateStar.Bank
