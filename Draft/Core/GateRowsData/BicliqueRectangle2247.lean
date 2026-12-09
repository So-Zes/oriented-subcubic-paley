module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs023NSound
public import Draft.Core.GateRowsData.Hubs414FSound
public import Draft.Core.GateRowsData.Hubs533FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2247

def table : Masks.Tables := Masks.Tables.stored Hubs023N.chart Hubs533F.chart Hubs414F.chart
abbrev Covered := Masks.Cover ⟨7,49,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x352548e06003, 0x2f5799c45c03, 0x309798e02003, 0x35471b515c71,
   0x31c702a43005, 0x330701f41005, 0x3528d9c05006, 0x30368ac4e203,
   0x3528dbf1d80b, 0x2fb65a04e058, 0x5e6983c188a838, 0x355a3465c63e]

def area0 : Nat := 0x3b46018a3360c5bb1af41da902c50d9e0e58716006df5d3f5b25635aaf3a1dd1a1b191db9000d008cbae68

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x355a12a5241e, 0x2e2621c47803, 0x2b43815c4006, 0x33181b409003,
   0x31b762107002, 0x5e6bb248f83e0a, 0x3558cc55c03e, 0x35481b8d9809,
   0x3557c2a4fa0b, 0x31c7da047e06, 0x32984bcd0238, 0x35492b891449]

def area1 : Nat := 0x55bf0a7880000002446ec2206000001820000bb7e14f4603189008a5a345828c74400022002c1223029172

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x325702a50431, 0x2f877a08ac31, 0x352a13317618, 0x33e8e3f08230,
   0x31b5526cea38, 0x3549b38d5c70, 0x3523495c5006, 0x33b7d9c4923c,
   0x35492aa50428, 0x3528fbe15220, 0x352662ecc438, 0x5c6b7411d47e3e]

def area2 : Nat := 0x24003400000a40180000051909029f000003e001468000000000a3400d1a345985c346ddd6000af02ce889

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,3⟩ ⟨5,3,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,2,3⟩ ⟨5,3,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2247

namespace Seven.GateStar.Bank

theorem r023533414 : AllLabels ⟨0,2,3⟩ ⟨5,3,3⟩ ⟨4,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs023N.fits Hubs533F.fits Hubs414F.fits Hubs023N.sound Hubs533F.sound Hubs414F.sound true 0 Joint.F2247.selected Joint.F2247.complete

end Seven.GateStar.Bank
