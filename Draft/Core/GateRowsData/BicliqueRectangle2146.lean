module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs023NSound
public import Draft.Core.GateRowsData.Hubs034FSound
public import Draft.Core.GateRowsData.Hubs112FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2146

def table : Masks.Tables := Masks.Tables.stored Hubs023N.chart Hubs034F.chart Hubs112F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xcee2a95459085610, 0xc19bc7e2d1185c1d, 0xcde0efc7720c6825, 0xd1646c54f9bcc625,
   0x68cec50a10bc09, 0xb2d6a8c3e1784809, 0xcc9e2e7458fc2e12, 0xc8dbcb62107c3a17,
   0xc19bc8d411583e1d, 0xd0228b6458cc5614, 0xc19dc9f369343a13, 0x684fd6822c9212]

def area0 : Nat := 0x2000001048f78802eaf6bf6

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x5f8de51a48841d, 0x6851568270bc12, 0xcde46ef652e08c43, 0xd09f0a1421602009,
   0xced6e842f0b81a09, 0xcf63ed0458902612, 0xca23ed85a2c4400c, 0xcfe2ebb4aa3cb056,
   0xc7d8a8b421482e12, 0xcddbcd45b0dc401d, 0xd1a6f1f680d44a08, 0xb4d92b5429782809]

def area1 : Nat := 0x1000002040070851005549408

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xbc1a0b6421784419]

def area2 : Nat := 0x1

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,3⟩ ⟨0,3,4⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,3⟩ ⟨0,3,4⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2146

namespace Seven.GateStar.Bank

theorem r023034112 : AllLabels ⟨0,2,3⟩ ⟨0,3,4⟩ ⟨1,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs023N.fits Hubs034F.fits Hubs112F.fits Hubs023N.sound Hubs034F.sound Hubs112F.sound false 1 Joint.F2146.selected Joint.F2146.complete

end Seven.GateStar.Bank
