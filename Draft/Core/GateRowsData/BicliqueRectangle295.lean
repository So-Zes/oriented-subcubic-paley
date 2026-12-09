module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs131FSound
public import Draft.Core.GateRowsData.Hubs451FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F295

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs131F.chart Hubs451F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x690f2521e4ca36, 0x6a1166b224f21b, 0x6a7166bb3d4087, 0xd064b2487a1c8002,
   0x610b2379245c01, 0xcea3cad1d8b82203, 0x659082d9402e0b, 0x6910179328ca55,
   0x600e5521902e07, 0x666d7591e8d62c, 0x6a31a55278ec40, 0xc59e8e5511bc6c17]

def area0 : Nat := 0x9a2f9cb771d5059c2ef01a60b94b7404504bc2d382bf2c001b42d189f43e78d9c4ef0f022400034047948c26907e40f50b

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x648e5521bcc817, 0x6751456a00de5c, 0x689013b0c8481c, 0x659258b2990024,
   0x630e1328f45427, 0x69f1387b088001, 0x69f105221cc004, 0x658e6541747004,
   0x6ad166b268f255, 0x594a8398e84616, 0x6990f602790002, 0x691016b258aa2e]

def area1 : Nat := 0x882140063525268a725bb2e51cc4b6c8b988862d850001908a629c032001611bb62188b60f8030002edb0000398a629411

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x68b1e679cc6c17, 0x6acfc75a58e850, 0x620f24f1c8aa01, 0xccdc27919054200e,
   0xc09bec360ae4c004, 0xcd5caad321685c29, 0x610b2379649c16, 0x6a7357d33d6617,
   0x6a0e63a0d85815, 0x683013b1406424, 0x674a8449acba1c, 0x68508640f45417]

def area2 : Nat := 0xc82314920215318a28922126b0013481cb3ca293480002c22a805000b28ee0b00020081240b2880204909a4d5053004000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x666d73416ca024, 0x6811e6ea98de50, 0x6a6ca532007a24, 0x604e656994802e,
   0x5cca8449740e04, 0x602c8541d8ba23, 0xb29649e492008017, 0xc05caa4340ec2e01,
   0xd1590ad3b0f45c06, 0xc61aca84a1bca031]

def area3 : Nat := 0xce5000028025ae2000500660c8001cb000000000000000280820b105208048158479070000ea4224c00000000000003087

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,3,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,3,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F295

namespace Seven.GateStar.Bank

theorem r001131451 : AllLabels ⟨0,0,1⟩ ⟨1,3,1⟩ ⟨4,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs131F.fits Hubs451F.fits Hubs001N.sound Hubs131F.sound Hubs451F.sound true 2 Joint.F295.selected Joint.F295.complete

end Seven.GateStar.Bank
