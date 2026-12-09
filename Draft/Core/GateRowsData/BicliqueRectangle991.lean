module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs120FSound
public import Draft.Core.GateRowsData.Hubs411FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F991

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs120F.chart Hubs411F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x35675a38e608, 0x3569f4909020, 0x333843a1201e, 0x356401244e0e,
   0x3255c8c84005, 0x35376390e439, 0x2bb480e4200b, 0x2b149a48881c,
   0x35672aac3c10, 0x356a9c753641, 0x35376394e400, 0x34190bad0244]

def area0 : Nat := 0x3e8c1ab766c18f5eac7bf56acfa716fd59b163cd807eacd8b1e0c98976e5d9f362dfa37eac79f56357bb5e3831b1c6418a10088bb466548f3264fab163c7a20609d9b367dfab7ebdfa610ad1ab76ec09b020c189160c582022c1010204589162c588162c58b122c48b542d58a160c48b062c589462c58b162d5a3162c58b16ad580100050a008858b162c5ab462d58a12015ab122c58b16240800000000000058b122c18a12200091000080

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3349746a10b2, 0x192b917608, 0x308722cd2692, 0x3565da086401,
   0x308742c8900b, 0x2b3491243c0f, 0x3518ec15c800, 0x3538e9c84004,
   0x3538f410200b, 0x3037ab90e639, 0x325662ed2081, 0x351a0b94f010]

def area1 : Nat := 0x3e2468f76040041e3c71b183430f5e38581003470f1e245081e3868f5ebd20a12347aa5e8808f5e3d5a35e3468d1a2440d0c38707448c70e1c383000428d89122dda3442468d1a644891e3d78f568d180001048d18035c9d5010ebd5af5cac7ab56b85275e183af52b562b58b97a20cb972b5cbd10e5c2820f5ea562d5e1d7af5e9978b5ebd7a418000000a246091a343a55ea042804001aa44b972e08a972c10a550254955ae4c8d7ab5e9

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x31e589243802, 0x35182b956449, 0x3317b2ed046b, 0x33e743457641,
   0x324721cc1e08, 0x298491e08023, 0x31e842cce407, 0x33e92a8d0434,
   0x35649a1c8840, 0x2e65c8e43c10, 0x3248f11c5820, 0x32d8f2cc8839]

def area2 : Nat := 0x9f065c0d6624d1dfad1c74326ad59ea60b99324500f7e9cd9b6003a2e66645a24055eb73254cd9fc55a1f20068f53194c9b3460d19046881041d12202001800e01188116e2cfa33c2c5182046850a44c15def1566022dd3b561cda24025c9afed10ab66bd88264c449976efe7b46815b97535f22142fc99dfefa2a44bdce066df12b32eac2242081a3000c1a154addb9f1ad1a000000000000008f8e7679eba488832000013225d8b2ee51a

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x2f573220b848]

def area3 : Nat := 0x40000000040800200080020c0010008081040400006000800000001020408002000010200000000000106000800204080000000000000000000000000400100000810000000000000000000000000082020018002

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨1,2,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨1,2,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F991

namespace Seven.GateStar.Bank

theorem r004120411 : AllLabels ⟨0,0,4⟩ ⟨1,2,0⟩ ⟨4,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs120F.fits Hubs411F.fits Hubs004N.sound Hubs120F.sound Hubs411F.sound true 1 Joint.F991.selected Joint.F991.complete

end Seven.GateStar.Bank
