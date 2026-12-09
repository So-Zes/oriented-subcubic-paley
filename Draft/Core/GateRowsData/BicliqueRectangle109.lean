module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs041FSound
public import Draft.Core.GateRowsData.Hubs451FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F109

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs041F.chart Hubs451F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x69f2080b04f240, 0x610f2591ac8e08, 0x666d7491405c10, 0x690f2521e4ca36,
   0x6a716652790e17, 0x6ad166b268f255, 0xccd92a44708c2e00, 0x683338eb214880,
   0x667166b1346824, 0x659258b2990024, 0xd5a6708791ac6424, 0x6751356994b824]

def area0 : Nat := 0x1610403de6c18600000009427509d84c503541c50a942459f30040031020182900f4190426d0bdc6e50bb44e3097424183

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x690cf5f0d82e01, 0xd213474340f06c15, 0xc05e4e4602546e24, 0xd3dcaa4248c82e05,
   0x6ad01652a0a02c, 0x6910179328ca55, 0x5f4ec379405c17, 0x690c9509bc8c2c,
   0xd59bab23e1bc1a02, 0x691248433d5632, 0x6590b531bcc024, 0x674f24d1908e1c]

def area1 : Nat := 0x4305ba0000001900800000025a28620000124429914886ab024218bc4344010620080000238bc6350003214783c00c68f

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x610e62a8d02e11, 0x685007a1546c17, 0x64d08731d0aa17, 0x6a0fa449c07a01,
   0xc05d8c8601d84806, 0xce9f88e281247e27, 0x6752864ac8f22a, 0x5aeb23a1bc6a15,
   0x6954892258f240, 0x610b2379649c16, 0x66b1a72304de36, 0x56479340f45c22]

def area2 : Nat := 0x480c8920010008c22669b9202401c86d0881a4a21ac0048960000000020018d00029010000000420490100001010620100

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x622eb511942c0a, 0x6750c608ec3e04, 0x668ca542087a17, 0x69505561bc6c01,
   0x6993a87a1c762e, 0x6a7166bb3d4087, 0x6a71e72ae42e05, 0x6431e561404008,
   0x69ecf651c4c017, 0x691186d190762a, 0xd3dbab23e1bc1802, 0xc59a4ab4b2248a32]

def area3 : Nat := 0x2690000000000004801000000000481000016a810046908004c0c420a00c0000004002300a00340040001028e234808109

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0xd123b08652c1482a, 0xc01aeb2349045821, 0xd221ef667b1ce42e, 0xcea32cf651b86c17,
   0xce5babe37968a008]

def area4 : Nat := 0x40000020000108000010840001020020000890002000000000000000000020200100000802000000041108c

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,4,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,4,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F109

namespace Seven.GateStar.Bank

theorem r001041451 : AllLabels ⟨0,0,1⟩ ⟨0,4,1⟩ ⟨4,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs041F.fits Hubs451F.fits Hubs001N.sound Hubs041F.sound Hubs451F.sound true 2 Joint.F109.selected Joint.F109.complete

end Seven.GateStar.Bank
