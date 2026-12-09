module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs151FSound
public import Draft.Core.GateRowsData.Hubs341FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F509

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs341F.chart Hubs151F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x659017d2c8aa2e, 0x6791c72258f240, 0x65b086e2c8f23a, 0x66719842c8f84a,
   0x69108793292c24, 0xd51f4f375ab8e20e, 0x6a4fa67ae8e455, 0x6670870abd1455,
   0xcce36f25d2c8ea0c, 0xb9d4883239046802, 0x6ad0875ac8ae06, 0x674eb471bca007]

def area0 : Nat := 0x4b000000413d8f0003ed7fdf0014902f94f735ae2b7dc5d0463900001d237cf0002a60fc1c080092b1056390a605d25fec

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x682f24b1d88818, 0x65923602c90055, 0x6670859170521a, 0x690f54711c1e0b,
   0x6671d591f48e05, 0x650eb419d08e0e, 0x610eb470c80e00, 0x69f358b300f204,
   0x6530f521e4aa02, 0x658e4602e4f239, 0x66708591742a07, 0x658ff6b238621c]

def area1 : Nat := 0x4d14c980900b684014b4842080000a2310d4134f484d349682102c0300001209487d9342541208000100b0cec034044962

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xd05f4cf419442201, 0xcb1caa8399600e02, 0xd024ae4439004813, 0xccdbec23c9002004,
   0x66708592acf255, 0x65901591546c17, 0x666fa521e4ca2e, 0x658b2461541801,
   0x652fd67a00aa04, 0x5d6b23211c1c00, 0x666f24c1c8aa39, 0x66703722ad2c47]

def area2 : Nat := 0xffcaa220000594101082040040b08801a07c302a231a4afb6df568023020be80002209c0240388b270090432803bd56ffa

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x6ad166eae48022, 0x6590151a00aa06, 0x6911d7d3589c07, 0x69ecf59170340d,
   0x5e4b54e9408017, 0x62d066bb3cf224, 0xb9dc8963791c1c01, 0xd2202963a15c822e,
   0xccde6952b8c81c00, 0xd59486b238841801, 0xcf99eb8591d8b804, 0xd3e42f267a60a03c]

def area3 : Nat := 0x424090000000000052400000013cc00008044581184000000022184008004d184004c8f3001420a001068c308

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0xd3283248ea1c8020, 0xd064096408f42610]

def area4 : Nat := 0x401000000000002000000000000010018404000000801

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨3,4,1⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨3,4,1⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F509

namespace Seven.GateStar.Bank

theorem r001341151 : AllLabels ⟨0,0,1⟩ ⟨3,4,1⟩ ⟨1,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs341F.fits Hubs151F.fits Hubs001N.sound Hubs341F.sound Hubs151F.sound true 1 Joint.F509.selected Joint.F509.complete

end Seven.GateStar.Bank
