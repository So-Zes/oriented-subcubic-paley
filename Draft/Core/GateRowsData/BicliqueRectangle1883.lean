module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs404FSound
public import Draft.Core.GateRowsData.Hubs535FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1883

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs404F.chart Hubs535F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x31c783a8980f, 0x3528e380e03e, 0x355712dc3c0d, 0x3543a930881f,
   0x2e770244900b, 0x31b711c47c13, 0x2e24ca44fc57, 0x32d909f0ea1f,
   0x33d96ba8ea38, 0x3558cb895c71, 0x32b3e920780f, 0x31c702b8ea1f]

def area0 : Nat := 0x16bc77b1ffc5ff000819d16fcd9b47bcd7f567c7bf1ffc9eb16beddb8426dff233c59d97feddb46fcdf7523e5df97fe8c3

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x35586b815c58, 0x319702443c0d, 0x656db66aa47813, 0x30379acd520d,
   0x32b8e32d5c94, 0x33d8d8f0260b, 0x35494ba1a210, 0x3529f9e0701f,
   0x33c909f4e058]

def area1 : Nat := 0x300009800000dd9ffc67700083db1bfc8fe1de400400a04d83051054d7fc1df9fa844751cf73d133fade54b547e56dc59f

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨4,0,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨4,0,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1883

namespace Seven.GateStar.Bank

theorem r013404535 : AllLabels ⟨0,1,3⟩ ⟨4,0,4⟩ ⟨5,3,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs404F.fits Hubs535F.fits Hubs013N.sound Hubs404F.sound Hubs535F.sound true 2 Joint.F1883.selected Joint.F1883.complete

end Seven.GateStar.Bank
