module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs202FSound
public import Draft.Core.GateRowsData.Hubs404FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1874

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs404F.chart Hubs202F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6a6ad428b42002, 0x3388c1b83616, 0x5cee5561d87638, 0x64cff539fc5021,
   0x68ee0519a44218, 0x33886b992228, 0x3155f1a0ce49, 0x3518d38ce63d,
   0x66b0d77398501e, 0x6a71e8caa12874, 0x69d0d3796c0a01, 0x34b6e26cf853]

def area0 : Nat := 0x82000021086650003b6f02100000184000acbc0000828a4000000040000f67210092c2f788400000210043008202eaa41

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3376227cec5f, 0x3538c3955870, 0x3554d9d0a002, 0x6331271188a218,
   0x638dc4da14e028, 0x66d1971b0c6631, 0x631127ab84761a, 0x3438d1a49e18,
   0x2fe692b0da30, 0x3466d22cb03b, 0x34e87334ec31, 0x68f1e8db71362e]

def area1 : Nat := 0xa0a8000000200800000007de820022200000260c24a98e08a9008000000100008422d241000040a41450804d006d109414

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x66d0270220300b, 0x671186b8e03401, 0x68f258f3fd583b, 0x3127530c7a18,
   0x34e4e1cc9830, 0x30d6326ce81f, 0x350711b8a204, 0x3186a9a87801,
   0x3156da28b61b, 0x35083b48dc18, 0x2fd6f1e0ec5d, 0x34e622f87630]

def area2 : Nat := 0x401800000024330903098000000002422524901080405842128a894800024310ca1001108000000c00014da1520208092a

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x66cff572b4c224, 0x69d006ab04a81e, 0x68ae5631a87631, 0x67118461a0c018,
   0x34e8a98c7413, 0x3514d9d8701a, 0x3368f3247801, 0x2fd5196c501e,
   0x2f072a8d125e, 0x354541d07401, 0x3508cb84e802, 0x31872ab8ec02]

def area3 : Nat := 0x200812911e4000041080040841390080802000022081128004000282800002280008020002000210822280088c3e001

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x31870aa87404, 0x33886b987a2f, 0x31e709b8b60a, 0x3383516c3014,
   0x6a5185694c2001, 0x5fca83b0b85021, 0x69d2f73220300b, 0x5fce65295c7a26,
   0x696f3501a09418, 0x68f024aa40621b, 0x6a9466dac10a5a, 0x644fd72a8cec3b]

def area4 : Nat := 0x1080004318c82300000000001540008000010400041491044000100400801b800004000004000100000810904000000090

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨4,0,4⟩ true 0 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨4,0,4⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1874

namespace Seven.GateStar.Bank

theorem r013404202 : AllLabels ⟨0,1,3⟩ ⟨4,0,4⟩ ⟨2,0,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs404F.fits Hubs202F.fits Hubs013N.sound Hubs404F.sound Hubs202F.sound true 0 Joint.F1874.selected Joint.F1874.complete

end Seven.GateStar.Bank
