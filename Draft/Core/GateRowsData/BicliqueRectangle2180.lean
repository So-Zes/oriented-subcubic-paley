module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs023NSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs134FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2180

def table : Masks.Tables := Masks.Tables.stored Hubs023N.chart Hubs134F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨7,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3467ab10c210, 0x19f495c4bb, 0x186b312428, 0x34e51a6d0430,
   0x15da086230, 0x17630c8218, 0x3457ebd598a3, 0x1a72089230,
   0x320499dc9410, 0x66ecc622844420, 0x33e92af0fe54, 0x2f86e3512420]

def area0 : Nat := 0x494000049652580000218002400049640000000008496400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fb5dd3bd97f7fe539fadf57b40005bf44ff50c7d2fcb7e85a25c0a4225809646d809202080000000082000000002581bf6fde7febfffff7fffbff6bffb77fb1dd7f6b50c552f67b9bf62ff8bfe2fdcbfe6ffcbb72ff8bfe2ff8bfa2ff89fc2fb9bf6

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x5f89f411882210, 0x2bb411187e30, 0x33676188c208, 0x3526e34976a9,
   0x3156e1846210, 0x32573b2c8218, 0x3467e389b075, 0x325719c4783b,
   0x2f5519a8c210, 0x33e66230fc28, 0x2a9308d44006, 0x1aa380f806]

def area1 : Nat := 0x52410100000000000000000000000001490524000212c049252c94b4403008612d100612d19440001dd05245085430100780f5010803601d4048021c2f000000000020097187fbe34dfd2fd4b4c2770df7bf319fd2f309c00014907be00000000000611184429208400000a48611000029000000004085031404671d185579f49650159a6c6115d753ff1942009a00939e7d2673dfcb6f61fda5f9f9d74641e8cd109b4967bf

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x345761043e08, 0x1a939ce23e, 0x33e49a284010, 0x31b7026d0830,
   0x3546a2289e05, 0x2fd71a84a43c, 0x19b4955282, 0x1a91c47c27,
   0x3558ab507010, 0x3508ca082e12, 0x34e411d47606, 0x325662a90a11]

def area2 : Nat := 0x88600008040000000000000000000000000000221800022188860000804000084201089004000000000084262380002218000000000000000000000000000000000000000000000000088618f0cb6908cad629aad905a41e3192c4ef7eaf8490321c0001040490000029000004105a41000000000000004900000165e4ba90060eb06b6010857400080061ed020800084344bad8e0401c0c500c10a0000000000161194e5739a21840a721c

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x5ecf5611785010, 0x171aa5183c, 0x192a4ce228, 0x33e8ca08b60c,
   0x3546caec8222, 0x3529f3806e28, 0x18e388ea0a, 0x171aa47814,
   0x1aa3817006, 0x34ea33d5466a, 0x3557ab8d4662, 0x33e901c02005]

def area3 : Nat := 0x58022800000000000000000039c0a48000048029a06d0000000222a00000000000000000221a8a68000000029a00020028000000800000080140008000000000200580400008000000958cd3610a042c1092003a01c19400004250480000b6de47f0000000210000021000000100000210400021080000000000800082ca102a4ba13f843a1ac80c7146a6fa14b86bd044000058666a01020218104429000239e8a6e06104846db06d2002

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x354541044809, 0x2e538194c203]

def area4 : Nat := 0x85400000001050000215041400000000000000000000000000000000000000000000000000000000000000000000000000854000000010500002150414000000000000000004000000000104000010400000000410000000010410000000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,3⟩ ⟨1,3,4⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,3⟩ ⟨1,3,4⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2180

namespace Seven.GateStar.Bank

theorem r023134111 : AllLabels ⟨0,2,3⟩ ⟨1,3,4⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs023N.fits Hubs134F.fits Hubs111F.fits Hubs023N.sound Hubs134F.sound Hubs111F.sound false 1 Joint.F2180.selected Joint.F2180.complete

end Seven.GateStar.Bank
