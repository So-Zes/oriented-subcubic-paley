module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs114FSound
public import Draft.Core.GateRowsData.Hubs453FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2506

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs453F.chart Hubs114F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x336521a8c218, 0x3478ab196e30, 0x3366e2911461, 0x3467eb509c30,
   0x34663264d418, 0x34b8ab711430, 0x2f85198ca228, 0x30b672fcbe28,
   0x68f266e311364c, 0x3337cac9408a, 0x33691a9cc618, 0x34e8aa6cf00e]

def area0 : Nat := 0x3e015bf966b55ffe7c0469537a1a5ca91364201d80f776bff00a11da97261ed7ca637f7a234003e0347bbffed519d0adeb78694e6decf47eb426b7feffceba53fc5d9d1fdf0fbf7dfcdac787e6dfee59f3ea79c7a73cf8056fe59ad5fff9f019e54dfe6972800db5807603dddafffdeb476b5c9872df298c7de8e960cf8005eefffb546763b7adf1a53983b3d1ded89adffbff38e94ff17674367c3ef5f7f3cf9f1f9a7fb9efcfa9e79e9cf

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x5faf4631606028, 0x68cf03d18c6018, 0x34e86b0c6223, 0x2ff781a8a218,
   0x32c6b26caa1c, 0x3288a4216461, 0x3236e1e0d437, 0x62af06a264ce30,
   0x34d589a8600d, 0x62aea53a4d1462, 0x3466a2f86e28, 0x66cf83c1a86e18]

def area1 : Nat := 0x7b902c600d001c027df3bfcd9a018e079d000977a9f8c22004335e81440009e0235a102403a05a3fe8016ed46cf67cfc019c0674881510b7daf58b2e001e0020d183677f8dddff67436ef17fe60a100171e7fb30f409ee5cf1c13418700137ce80364bd805f8c00025dea7e3088b80dfdfc930066780ff6a48022e8139fe4005fb53e3dda2003e773997e3445edf7ff66ca816786ff772cd1ffe36fff8bd0f9ac7bf983041c5c7bfeec85

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x32c6d9acaa07, 0x3467fb188018, 0x3334da38a218, 0x3156a2651418,
   0x6812b7eb50c629, 0x32b7eb513861, 0x3367eaf8fc30, 0x32c7eb517c85,
   0x30e63a8cd430, 0x68cf84d8a03e10, 0x34e893714651, 0x3157528cb407]

def area2 : Nat := 0x280408000000003c0000200d800800005800778db0000000071ec51301bb5be083c48034002028d980468de2d0c09220e07dff7a4066b3fd36c0980a7e373b16ee56ed6d8647dc08a6644e814607ba5bfae007808394a0103c4000634004500000000118047000204f0134004000000001a00007272647cc00d0500007660000050b13770083a4f21cdb121ad17cd5fac129961d2c1cf4021cd71c3f7a02090f66151d2002144ecdc6120b7

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x3484b1acbe0e, 0x3465198cc218, 0x656de67b156447, 0x3464d9f0980e,
   0x3338431d1c49, 0x30875ac92437, 0x30475b0cd418, 0x34b7e99ca218,
   0x666f8471788033, 0x33a8ab51868a, 0x30063ac11437]

def area3 : Nat := 0x2a003f60365f80da000007c0011f3a280bc0004c2d00040006ec00004e00000008b600fdfebed5bff9d9e5024c0c502ce8e26176c0fcbd71fef4c33a3e167a3908478dddc600ce1ab050d6d7ef477f10552560008224000000000000aff802c01f0bd47c01102f25810000001000000000000000000000000000000000000000061ba00b40312fcab00040a093c6d802c00808d97801600424343c00b040c0911b004408604b54800600008

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,5,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,5,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2506

namespace Seven.GateStar.Bank

theorem r034453114 : AllLabels ⟨0,3,4⟩ ⟨4,5,3⟩ ⟨1,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs453F.fits Hubs114F.fits Hubs034N.sound Hubs453F.sound Hubs114F.sound true 1 Joint.F2506.selected Joint.F2506.complete

end Seven.GateStar.Bank
