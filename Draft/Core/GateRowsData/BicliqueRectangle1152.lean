module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs034FSound
public import Draft.Core.GateRowsData.Hubs140FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1152

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs034F.chart Hubs140F.chart
abbrev Covered := Masks.Cover ⟨28,14,196⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x84a9e32, 0x8254832, 0x8754832, 0x9a49c15,
   0xa849c15, 0xa15de15, 0x9656415, 0x93e7415,
   0x9393a23, 0x8410e4e, 0x9413a23, 0x9667415]

def area0 : Nat := 0xbcffdbe1493fbf421afbffefd086beeffbf9ef6fbf04134b6a4fa114e5fbffbfbef75ddbe7cfafdffffbdff775da4f8000

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xa209c15, 0x9013a23, 0x9ac9c15, 0x970f623,
   0xa1dde15, 0xad9e415, 0x96cd615, 0x9ac9c23,
   0x89602a4, 0x865d64e, 0x8814832, 0x935e415]

def area1 : Nat := 0xe53fefb794fedbe53c802ffffed3fb4fb4fe53fef3dd77083d77e19ff7ff7dfff7ff5ffffffffffffbdff53f6fbd77e197

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x8269064, 0x8de7415, 0x8491c32, 0x990a415,
   0x859ee4e, 0x8269e32, 0x8cdb015, 0x9913a23,
   0x82a1e64, 0x86d484e, 0x9053a23, 0x8ae8687]

def area2 : Nat := 0xffff7fdffffbecfffff7ffffedbffffffffff7525dffffbfd73d9cf608642190865cf60864000086421973d80000001cf6

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x9be7415, 0xa7c9c23, 0xa2e1e5c]

def area3 : Nat := 0x4d32c2b0002c2b4d300004d300000003f6f4d300004d300006d39b4e0002c2bb9aff6f292ac2b0002e6bfdbff6f4d30a4a

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| area3)) = mask 392 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join checked3))

end Seven.GateStar.Joint.F1152

namespace Seven.GateStar.Bank

theorem r011034140 : AllLabels ⟨0,1,1⟩ ⟨0,3,4⟩ ⟨1,4,0⟩ :=
  Masks.labels Hubs011N.fits Hubs034F.fits Hubs140F.fits Hubs011N.sound Hubs034F.sound Hubs140F.sound Joint.F1152.complete.read

end Seven.GateStar.Bank
