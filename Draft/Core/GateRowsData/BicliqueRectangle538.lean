module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs232FSound
public import Draft.Core.GateRowsData.Hubs440FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F538

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs440F.chart Hubs232F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x659012a8c05c02, 0x5f4a43c8a04804, 0x1843c8f255, 0x32d8b3ad2c63,
   0x33380bad6447, 0x658d7591e45c02, 0x690f24b0602e01, 0x610f2651a04802,
   0x683297333d0640, 0x350954211c47, 0x32d64a588e20, 0x32c9233c2202]

def area0 : Nat := 0x800d0056430d7f880977ceff80413482e72ddfd50ce4bbf7f800d0052001c536905100a5a98440081a424434108a0ebf7f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x69b4892389a296, 0x2fa5c9004404, 0x33379ac8aa1e, 0x6831367b095855,
   0x59eb94c200e645, 0x3414b2001801, 0x32d75b192c1b, 0x3419233d725c,
   0x33384321005c, 0x679084ea005c11, 0x5fef23f1d0e255, 0x65aeb64a38b250]

def area1 : Nat := 0x4b40080a60119c0000080230a0840400af84851492218148440139a66ff5ad0c6114854f4a8ef21c1ef8000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x658cc4b1e4e00e, 0x333799e4ae01, 0x2cf53204aa17, 0x32f954208e07,
   0x340813c90024, 0x32c843c8821c, 0x2fa59208aa07, 0x32c80b20aa1c,
   0x31675a90f20e, 0x3474e9e48e1c, 0x32c84374aa11, 0x2f23c9a88022]

def area2 : Nat := 0x909fa7dc017453082218d0000a68000124082641ccf91741100450c40002af1000000000000400090af0000000082ee087

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x33384320b817, 0x32b7fa38c646, 0x34191b5d0255, 0x33378b08f255,
   0x674fa74ac85c01, 0x68108792e54887, 0x59eb940114220c, 0x6530c843c84810,
   0x610f44b1e41e0b, 0x5f6cf4c200e240]

def area3 : Nat := 0x40100000100240000100600000400900250000104400010010200000000015d1040d11212400024801b0130d0046130405

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨4,4,0⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨4,4,0⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F538

namespace Seven.GateStar.Bank

theorem r001440232 : AllLabels ⟨0,0,1⟩ ⟨4,4,0⟩ ⟨2,3,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs440F.fits Hubs232F.fits Hubs001N.sound Hubs440F.sound Hubs232F.sound true 0 Joint.F538.selected Joint.F538.complete

end Seven.GateStar.Bank
