module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs044FSound
public import Draft.Core.GateRowsData.Hubs211FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F933

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs044F.chart Hubs211F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3126e2288a2c, 0x69d156ab0cc605, 0x674f56a2cd1061, 0x69d0d5194c7a26,
   0x65d146a234c42d, 0x66cfd5d9ac6820, 0x3568ac354639, 0x2d455984a200,
   0x600d24514c702d, 0x69cf24d94c2008, 0x624cf532691461, 0x68d0d619ccdc1b]

def area0 : Nat := 0xa42538200026fb00002a87ffc3e618e0974afec7ff6fbe79b000394f000313d00019ff165eb4a85a2010edbd8973f7fb7f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x68d0d51a18be02, 0x356451a8a200, 0x62ac3559e46826, 0x5d4e6509a8a21a,
   0x5a4c649a28a216, 0x62aa3431746808, 0x69cc64d9fca614, 0x34e9b3f5c8ab,
   0x3558eacc7200, 0x3568eb8d5641, 0x5f2b3450c45a16, 0x66cfd6497ca620]

def area1 : Nat := 0xa2c00da0001ce7072b9ed826b9cb178a89af67611d124bcff80680000002673992e65d09a264d98ce41399240649888655

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6893a6e214d45b, 0x671166e1a86e16, 0x66d1d7918ca604, 0x69d157b3197e08,
   0x68d0d6198c4e26, 0x688dc51228c205, 0x5b2a24ea28b651, 0x674c74e228a227,
   0x6a31d4e188802d, 0x684d4351307a2d, 0x68cea519b8c003]

def area2 : Nat := 0x25f302ac6ba00001e00faa4aa0aaa4b28006587024000021088860000858e1f686963f63bf23419f5e87c8f6

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨0,4,4⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨0,4,4⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F933

namespace Seven.GateStar.Bank

theorem r004044211 : AllLabels ⟨0,0,4⟩ ⟨0,4,4⟩ ⟨2,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs044F.fits Hubs211F.fits Hubs004N.sound Hubs044F.sound Hubs211F.sound true 1 Joint.F933.selected Joint.F933.complete

end Seven.GateStar.Bank
