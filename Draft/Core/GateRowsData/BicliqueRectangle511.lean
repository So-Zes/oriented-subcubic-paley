module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs241FSound
public import Draft.Core.GateRowsData.Hubs341FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F511

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs341F.chart Hubs241F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6550674ad51450, 0x66cfc582308a0a, 0x65f1573a850614, 0x654be3e1287a22,
   0x69d227a2549208, 0x68cee49a48920c, 0xc55eaf46326c4201, 0x6970e78a487622,
   0x66d2f73208b20a, 0x67d2274acc9408, 0x674ce4a9f0a651, 0xd4602c84a9682004]

def area0 : Nat := 0x5b0000238a3a28000deee5b1ce2ae8a220a68b36cc708b00d0045c26f0bd636c0316834834627d0fb40eea35ea568c

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x64cee4aa0c9210, 0xcaa2c94491641401, 0x65ef9729e82800, 0x6650578acc9429,
   0x65d1e519f06420, 0xcfe4ae54a9682604, 0x5f2e7538e81801, 0x6a6d45620cb401,
   0x67ef67a2f96a6e, 0x651157629d240a, 0xd568d167a250ba41, 0xbe5d8a33d1382e14]

def area1 : Nat := 0x9a2f80b0000609000459100030093c642013444501200228b062210900000004012789c80d00440059840a2bd084808002

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6a107762508a21, 0x640b8561e87622, 0x6752a811f0c82d, 0x67f2c672e12404,
   0x650f36b248a80a, 0x64cfd76248a811, 0xbd5cee5490e84000, 0xd0190bc469842002,
   0x665066ba551a61, 0x696f678a34e60c, 0x65116662c0a830, 0x664f678a54ec59]

def area2 : Nat := 0x961b10e0420108000018e0c215042000108943b10a0001693ff6c41088080000002b0a1040202800b693fd445b3

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x650b0419503010, 0x65d255e2349410, 0x5f2e451a28c218, 0x66d01662306a00,
   0x62cf678b214c29, 0x690ec4d9184010, 0x6ad055a9e87a04, 0xca1ecec4e9e82802]

def area3 : Nat := 0x5d4400049240000002002000000000042004e2ac0309041010002001000008400000008a22001000a88e80026890000004

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨3,4,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨3,4,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F511

namespace Seven.GateStar.Bank

theorem r001341241 : AllLabels ⟨0,0,1⟩ ⟨3,4,1⟩ ⟨2,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs341F.fits Hubs241F.fits Hubs001N.sound Hubs341F.sound Hubs241F.sound true 2 Joint.F511.selected Joint.F511.complete

end Seven.GateStar.Bank
