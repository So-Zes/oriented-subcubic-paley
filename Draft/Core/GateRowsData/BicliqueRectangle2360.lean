module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs341FSound
public import Draft.Core.GateRowsData.Hubs544FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2360

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs341F.chart Hubs544F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x656cc62b0d0441, 0x2d4411e8c208, 0x2f466228a210, 0x6510941a08b209,
   0x67c97421642210, 0x325681948c20, 0x64cf44d9606210, 0x67d2574a4c4611,
   0x67f15762490610, 0x65cec619949220, 0x32692b510459, 0x65d07582912449]

def area0 : Nat := 0x10065090003f8b8616e8bb4a6509f20f7a9d696da91004509300650906a338bb61b793b4a2509d62f18f720edb316a6f9b

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x66cb8491248a08, 0x34e82bd06420, 0x5fcdc519646620, 0x67d257ea248208,
   0x663057a2d0f466, 0x5dcd6499e88a20, 0x662ec6326d2410, 0x64ef4661889410,
   0x33692aed0415, 0x32e82accf430, 0x64f255b1184420, 0x5eacc3e1508228]

def area1 : Nat := 0x6b0a0837ee42000000108b08629304220220020c2274a42807f6bd2a1204000feb0a08020afaa2005da6242018a9869b48

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x5f2ec3d9044a08, 0x65505522486c20, 0x6812267acc8208, 0x66d0274a7c9220,
   0x33e7a24cd441, 0x3256b24cf428, 0x2f44da08f441, 0x64f25681e84420,
   0x65cef4e2489220, 0x650cc491585620, 0x5eec4469648220, 0x61aec619b4c241]

def area2 : Nat := 0x4c24403810e82310a4a00db0e00b0181621298c840db2ff2b0002db16008640f806000d0076d1200b24140068009a0ef41

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x654ec491245820]

def area3 : Nat := 0xa20800000001000002000000000000000000000000000000000000000000000000000000000000000000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨3,4,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨3,4,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F2360

namespace Seven.GateStar.Bank

theorem r034341544 : AllLabels ⟨0,3,4⟩ ⟨3,4,1⟩ ⟨5,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs341F.fits Hubs544F.fits Hubs034N.sound Hubs341F.sound Hubs544F.sound true 2 Joint.F2360.selected Joint.F2360.complete

end Seven.GateStar.Bank
