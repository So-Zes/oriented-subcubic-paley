module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs014FSound
public import Draft.Core.GateRowsData.Hubs424FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F27

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs014F.chart Hubs424F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd42751d8b384642c, 0x69f2371274803c, 0x67516763998032, 0xc05c8892a8c05407,
   0xd15ccdd39190b801, 0xd21e4722e8703015, 0xb6948791c8a0460e, 0xc05c4a4438d86006,
   0xb2d48893a1cc9c06, 0x6aa993598cae15, 0x6752467a74aa2d, 0xd4a8d0843970340d]

def area0 : Nat := 0x5c52e124437906b08de3739aea1b441680279d4e3274b7f16479852808419ce20097f72da000042100004e7c0006bf4430

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x62cc863a1cb811, 0x610e66ea810e2d, 0xd5600b2388c82a08, 0x6a90f592b8640d,
   0x69101792ad4823, 0x6511b80b58a02a, 0x5bab243970480d, 0xd2de4ae320c83e08,
   0x5f0f271ab89c23, 0x6ab338cb00c813, 0x590a7471384c05, 0x666a4439703e1a]

def area1 : Nat := 0x8e00090c954238808600006c8000086000086a00004b5826023d882a00053df010000882d40000a7000023c800080118df

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6acca4b1ac2a10, 0x62cdd321702004, 0xd123ac85116c2a04, 0xc71fadd5921c5a13,
   0xc59aecf63ae4e432, 0x33a9233d0e32, 0x62cec602acc85a, 0x6571b6b1e4ea2a,
   0x602d63f11c7003, 0x690f0522242a14, 0x691086ea1c5a0d, 0x602dd591705213]

def area2 : Nat := 0x4124200009c5f94be25af194000892b94e0000000802012a1ad0008042618c802201035a60020000000900000817f632a

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x5ba9d438dc6422, 0x68316601906424, 0x602d650a64aa2a, 0x69f164e990923d,
   0x697016ea58e222, 0x63a9d3211c8a2e, 0x6751679274f255, 0xd528ec6521ac3606,
   0xd2e2cc8571a8940d, 0xd561cc832154200d, 0xd123af2379342a0f]

def area3 : Nat := 0x480120042008416907d50100000043000008a8000000048111c001804204ec2000c0277ec00800000000001d5b0228080

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,1,4⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,1,4⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F27

namespace Seven.GateStar.Bank

theorem r001014424 : AllLabels ⟨0,0,1⟩ ⟨0,1,4⟩ ⟨4,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs014F.fits Hubs424F.fits Hubs001N.sound Hubs014F.sound Hubs424F.sound true 1 Joint.F27.selected Joint.F27.complete

end Seven.GateStar.Bank
