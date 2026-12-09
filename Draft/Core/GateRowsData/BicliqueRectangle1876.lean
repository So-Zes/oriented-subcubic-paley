module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs211FSound
public import Draft.Core.GateRowsData.Hubs404FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1876

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs404F.chart Hubs211F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x67ca342934601e, 0x69cd45017c6e18, 0x689006b9c46230, 0x2fd692ccc228,
   0x66d1579a6cfa1e, 0x6a500511206228, 0x62ad25fa28fa3e, 0x6890e6230c4c20,
   0x69afd71240ea30, 0xb5538852f968340a, 0x664fd619344818, 0x68d0b5f9a4500b]

def area0 : Nat := 0x424004908c001042018c000058114a418916305ac1484081142d10938a4401002048414d049830e44c136385be1009da9

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x66c9b441a0a627, 0x689256e2950c4d, 0x34486bb0d435, 0x65d0e81bd1b628,
   0x59ac33f1889228, 0x600a3451a49a18, 0x66d156cb04b20a, 0x34e7fa8cee30,
   0x315749a8621a, 0x33e7ea8ca62f, 0x3156a24cd42f, 0x66d1579a6cae0b]

def area1 : Nat := 0x99aa020842202404248208096128a49200100a603081880004000230842a065014a00281d602081be852410f0604081

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x68900743115230, 0x688c4511bc7818, 0x69ccb622488618, 0x69cc4511f4a23e,
   0x68918803717430, 0x64d15619607418, 0x67f367326d1461, 0x3155f1a4b218,
   0x336873d09a28, 0x3056e26d1461, 0x66cc74d9444c1b, 0x6891c51240c418]

def area2 : Nat := 0x65104a0348534f00d104355140030d94a0f00953482c1882808600005204044000020108100481a000180800a60000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x69afd692fc300f, 0x62ad54d980682c, 0x66d156fb24dc16, 0x68eff6da650c5f,
   0x600db510c45001, 0x69adc5626c9a2f, 0x62adf4d96c5014, 0x5a8be34168a218,
   0x6731c86b113690, 0x6a54e8aa80c448, 0x65cd259a289030, 0x68cc3349643013]

def area3 : Nat := 0x92e80001080484024208c9ca06a893fa19c06e04841ae800300084310400000800a0010002510008a012802200081ca003

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x64d0e78a98d428, 0x66d156caec7030, 0x688ff6db0d5a8a, 0x68b026a234c431,
   0x62adc5c26ce661, 0x66d208ab71143d, 0x66d0262218be22, 0x68cfd519f4b246]

def area4 : Nat := 0x10000202240040108089011000202200004100248000000009410401200004100068041002800000004001

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨4,0,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨4,0,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1876

namespace Seven.GateStar.Bank

theorem r013404211 : AllLabels ⟨0,1,3⟩ ⟨4,0,4⟩ ⟨2,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs404F.fits Hubs211F.fits Hubs013N.sound Hubs404F.sound Hubs211F.sound true 2 Joint.F1876.selected Joint.F1876.complete

end Seven.GateStar.Bank
