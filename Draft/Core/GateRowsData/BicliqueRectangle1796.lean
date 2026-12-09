module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs112FSound
public import Draft.Core.GateRowsData.Hubs305FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1796

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs305F.chart Hubs112F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xcbdb4af52a14a629, 0xd267f0d83a70bc21, 0xcca2abe459184214, 0xcddea953e160560a,
   0xcaa2ef1499e04a14, 0xd0e04d55c230421a, 0xc393e8c2d0cc5022, 0xbfd94a6230ac4c08,
   0xd26630778a70421b, 0xce21504581685e0a, 0xcde04f14a1f04a10, 0xcdd2a7c2d0ac3c0b]

def area0 : Nat := 0x118d46201a80628d4375fed80

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x686fe528b4521a, 0x604db62a30a019, 0x66f02789f06a25, 0xc99ecf04f9684219,
   0xcddcebe3e198300c, 0xd1e04e7328bc4019, 0xcbe24bd589f04c14, 0xd2e1cc53f9182208,
   0xd15407c318fc4a0a, 0xd1e04e7468cc4019, 0xcc60cde4e14c481e, 0xd0dfca548934300b]

def area1 : Nat := 0x2402134e413000402d0000003

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xd0dfcea529a4600f, 0xd0dfcd252930501e, 0xcca0cc15822c9e16, 0xcddecf04f9f48625]

def area2 : Nat := 0x12000800200008

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨3,0,5⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨3,0,5⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1796

namespace Seven.GateStar.Bank

theorem r013305112 : AllLabels ⟨0,1,3⟩ ⟨3,0,5⟩ ⟨1,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs305F.fits Hubs112F.fits Hubs013N.sound Hubs305F.sound Hubs112F.sound true 2 Joint.F1796.selected Joint.F1796.complete

end Seven.GateStar.Bank
