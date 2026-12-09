module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs121FSound
public import Draft.Core.GateRowsData.Hubs131FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F996

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs131F.chart Hubs121F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3568eb20d647, 0x675166e98c0e01, 0x6830679399726b, 0x67533833750e1c,
   0xd3e1e94471ac5e0a, 0x5ba9d439006a1c, 0x5fee43917c8e01, 0x6ad1267b1d5674,
   0x610ab200e43800, 0x6ad1d70a708037, 0x665245c9e4e64e, 0x62ccf6321cb80e]

def area0 : Nat := 0x902d7593987eb36d85b691a40b600001691eda40009a4ff7bf09fd0bb3af5570b2bdffffb8fe827805146f3b59df4bfd29

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xce248da5a9ac4821, 0x682eb4a1cc3c0b, 0x69f06791e46814, 0x6711d55a00ce3a,
   0x68ef268a9cc816, 0x68ac637120802a, 0x6acb2401c80e00, 0x6ad1d641cc9847,
   0x3448eb3d280e, 0x328802ac801c, 0x664c9601e4aa0a, 0x604d5482006a23]

def area1 : Nat := 0x8005241f4a4d29f98f755e0cc000dd64000bc9c000e4a60018849e4931c1f61fdcff7227c280239c37f3bcc89e8ab49641

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x69d46642388e14, 0x61afd75a386421, 0x648e6569908e0a, 0xcae3af25a86c2c08,
   0x683246b2d4aa3d, 0x674dd591707607, 0x6ad1d72a748037, 0x6751d55a00ce3b,
   0x6ad1667b1d5676, 0x63ae451a511c0a, 0x61ef25c1b82803, 0x666f96c9fcea23]

def area2 : Nat := 0xd43704d2d05443292718b0533fc12000000be270050b1310df08f50da00f6bd184512512800001e906112001525e01ff17

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x66708741409006, 0x6ace2649c88e26, 0x675166d9704e03, 0x608eb559b86820,
   0x68d3d922e4d647, 0xca62cd34e1dcb846]

def area3 : Nat := 0x800000020000040800100000100000000008e400000002080004140100000000000001a20400000000004c07c010000080

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨1,3,1⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨1,3,1⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F996

namespace Seven.GateStar.Bank

theorem r004131121 : AllLabels ⟨0,0,4⟩ ⟨1,3,1⟩ ⟨1,2,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs131F.fits Hubs121F.fits Hubs004N.sound Hubs131F.sound Hubs121F.sound true 0 Joint.F996.selected Joint.F996.complete

end Seven.GateStar.Bank
