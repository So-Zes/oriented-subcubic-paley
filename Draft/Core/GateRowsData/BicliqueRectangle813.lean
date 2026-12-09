module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs143FSound
public import Draft.Core.GateRowsData.Hubs150FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F813

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs143F.chart Hubs150F.chart
abbrev Covered := Masks.Cover ⟨7,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x18e9c8461c, 0x155990200e, 0x1722ac1c07, 0x17221ce440,
   0x1ab3e9cc54, 0x172258aa2e, 0x1ab474f202, 0x1961ccb215,
   0x1a2c20aa13, 0x1401e8760e, 0x1964601e07, 0xd59ba80]

def area0 : Nat := 0x16d2499c4367ae16d67d99f6f52ddf3f19f17d26dbc4b45b416d27b8cd767be16d67599fa752ddd7719f17d0651c6f47be36de41bc43638b36fe559bfff10fc537fff36dc411f6fc41136dc7bb895429634bc511bffe1060840f6b37dc411b6fc7bf36de49994b618f20084d1b7ee009c73e80336de4dba0ac41116d673b8d7639f16c44d197fe00bcf7e5bb16d64db96f469b16d4498109472814247d11db44211d2434816d66d90430000

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1ab2acaa01, 0x1391946c07, 0x9c89c07, 0x1a4170720e,
   0x18ea910033, 0x1843911667, 0xaad0e40, 0x16f2587211,
   0x1ab4216408, 0x1ab4008016, 0xc759e5c, 0x1999c8bc37]

def area1 : Nat := 0xf7bfdbeb26efceb4bd8a6eb26dbf620adefb08d28b00009f6279119420058c704398ea27a8104610c8e623a19fa00001b4e7b7dbeb06fdceb4bd8cae306d2f610adefb28d0cb00001b4b3994b28228a4a80288ee0a2a09a0208840b1a9afa00008c6f7bb59fa025a4b01298eafeae46b610c86237a9bfb94a4ce6d044c32b04fd4ab4ad80ad086d2f610bd6bf1ec0000001050d6f751fb2658c70308c28f6ae46b610dce355e5d3996f5472

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x17591c8000, 0x199bc8ec24, 0x1840e4461c, 0x1ab320401c,
   0x1842ac6403, 0x1a1258bc0e, 0x1ab2903207, 0x1722ac2207,
   0x1591c82a07, 0x19d36d5096, 0x1ab0e4540e, 0x1471ac8e1c]

def area2 : Nat := 0x80c209b86b50048007115e36619fc417001804e9f882e4000e57d393ee7f9cfcbd7f557b5e39fff7dff7dbddf71fd7f10f044119302018c70001841f37e09a631fdf71041841024000002522928e7c040cbd7755fb9639fdd542c4dbdff71594400086d319bc6f58c74215841f3ff19f631ddf712d3cf982e400084833998aed0c14985651db660995b4557159c76d9dbe40002108000e4bc8424114000a18310f210800001060202108000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1ab258d81c, 0x18c3a06407, 0x1ab3e8ac0e, 0x1842c8f239,
   0x1ab314ee0e, 0x1ab3e8721c, 0x1522002607, 0x16f31d6439,
   0x167a90aa01, 0x18ea58ee3d, 0x14ea008e39, 0x1a433d484a]

def area3 : Nat := 0x108229bb0ce0a7baeca13b08eebbd8c6027b08ec2312c229b8263109d09661184957190002001d8dc2200410000000209859d331b50d7697849d759c11620bd8fe2275dd775912c200f4940218b08c401b08de53f09ec230000020f9cfe7b0000000cb6331bf09e613b49df5bf09ec23d8de223fddfe7b000209b92e210b1046697808c611000200b584622710c010012c209b001229a00830870208000c10629ac0b50c20003249000209e

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x16e9908000, 0x1401c88e00, 0x16ca1c8002, 0x1a421c8002,
   0x167a1c8e02, 0x1a43e9e405, 0x180b1caa06, 0x1962b03807,
   0x16b3155807, 0x19d3c9640c, 0x1ab1b02a0e, 0x1ab1dcd00e]

def area4 : Nat := 0x470106c42c104c47d0410cb310fe12c12844740000008000006000bc434103c45d1490ca310fc13412a447400000000000000009000400100000090000000000400800200000000000416921bcc6c140c04d4418cab10fe12c1285965659c86c00000006198866041b08ec6b80884010104028b08ee7388680004109219c87404304115498088000411402a5d55659c86c000431940940070c7b08ec234100401431c000f9cfc2b4214000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x1ab4592c34, 0x172258a840, 0x19d2c8ca55, 0x1962910056]

def area5 : Nat := 0x41040284140000414411000210584140000000410000052614d000000000000000000000000000000000000000000051414d00000000000000000000000000000000000000000005140000000000000000000000000000000000000000000000000041040284140000414411000210584140000000410000052614d00000000000000000000000000000000000000000005144415401001210b00096510000000842c00200016510001505

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5)))

theorem complete : Covered exteriorArea :=
  ((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨1,4,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨1,4,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F813

namespace Seven.GateStar.Bank

theorem r002143150 : AllLabels ⟨0,0,2⟩ ⟨1,4,3⟩ ⟨1,5,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs143F.fits Hubs150F.fits Hubs002N.sound Hubs143F.sound Hubs150F.sound true 1 Joint.F813.selected Joint.F813.complete

end Seven.GateStar.Bank
