module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs124FSound
public import Draft.Core.GateRowsData.Hubs443FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2473

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs443F.chart Hubs124F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x69d156b269328c, 0x68d206a21c2c0d, 0x67501783ad288e, 0x69ef2659f06407,
   0x690f94ea38f047, 0x658fd7d3a8f845, 0x61ef1321547e0e, 0x664d663ac11461,
   0x68d2c67259225a, 0xcd9f0cd230882a07, 0x67f046a33d0c1f, 0x5fafa73a6cfe11]

def area0 : Nat := 0x8480fc00008b638d8a932b48eb23adca963adaadf842082b000396fc002476b9b9b69a537f39fdefd5dbdabd7e

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x667235a990801a, 0x6511675a90b047, 0x69b3d7c2fcfe15, 0x67f2074ac9366a,
   0x65f066e2289c37, 0x5f4f151a59064c, 0x674f97811c3e0d, 0x67b2b80bc56e0e,
   0x65523671e0b622, 0x68d0667af0f06c, 0xc35e07f2290c1807, 0xd1a64d64a2384a08]

def area1 : Nat := 0x420012104344526e98672158073d1c6d7b75fe873957702c80000c202942184b0845c0b7b0ea01752ca4124021c2b9

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xcf66f2b7c26d180e, 0x674f94ea511c47, 0x60cf9782d4d647, 0xd219aa52f918501c,
   0x66d117c30cd646, 0x68d2c8aa30860c, 0x66528833acf04e, 0x67b067820cb030,
   0x67af8771a88a31, 0x60edc5a9acce61, 0x67f2074914260d, 0x6893f903a52813]

def area2 : Nat := 0x4000000000a9c50480120e14e010e79b15644938c6620f8070000000517d40402410054005447517549042550055071406

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x68d0b73a90d626, 0x68cf9782c4f00d, 0x5f2e93511c3e19, 0xc11f2e9400c8260d,
   0xd2d9c91461a4a643]

def area3 : Nat := 0x670000100000000101080212400000000092110000000000000000020901200000800000000020908200084

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2473

namespace Seven.GateStar.Bank

theorem r034443124 : AllLabels ⟨0,3,4⟩ ⟨4,4,3⟩ ⟨1,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs443F.fits Hubs124F.fits Hubs034N.sound Hubs443F.sound Hubs124F.sound true 0 Joint.F2473.selected Joint.F2473.complete

end Seven.GateStar.Bank
