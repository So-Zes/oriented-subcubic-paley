module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs110FSound
public import Draft.Core.GateRowsData.Hubs244FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F980

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs110F.chart Hubs244F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x65d0559a480600, 0x60aec491a8a22a, 0x66d2586aece420, 0x67d157230d7608,
   0x64d0559a491449, 0x69d3e92a6c7210, 0x6acec62284a201, 0xc9598bb208803c14,
   0x65d0549a28c239, 0x65cec6aacce449, 0xd399882321807810, 0x65cd4491449215]

def area0 : Nat := 0xfe47f8bdc77f8df41fe1b02202880023d033423e99dc14000dfa7f9a7e6ff6abeafbdbbcaff897f0bfaafe844021ca3fdb

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x67cc35da088208, 0x65d055996c9207, 0xcfa3ae464a502004, 0xcfa4ac6319044004,
   0x64b0d662ec8220, 0x64ada5d9044002, 0xc99b8b3491c81e0e, 0x5d8d4599a89223,
   0x65cd44916ca203, 0x67d1d6198c4010, 0x67d25430f44010, 0x65cf5761843c0b]

def area1 : Nat := 0xc20e180de0f682f40e9035707f83fe05501c20fdc38a080008a09b08ae24180220afc92d24980ff271018422b8d8a08000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x68d25662ece65d, 0xd59f2bb391a01002, 0xd46650d722ece453, 0xc897682340e43c10,
   0xc15d8dc491443801, 0x65d0572248a649, 0x60aec59a48dc39, 0x674ec499c4921e,
   0x65d0559a490a0e, 0x67ef66faed0441, 0xcf998bb318d42002, 0xc958cbb410d41001]

def area2 : Nat := 0x98261011820008fe67885e22928c1240a880000000c862f8bab83d294e2b5096e8a3822f0df8a0001201ae880005807d29

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0xcf9c8c3319545c10]

def area3 : Nat := 0x82080000000000000000000000008008000000000000000000000000000000000000000000000000000000000000000000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨1,1,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨1,1,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F980

namespace Seven.GateStar.Bank

theorem r004110244 : AllLabels ⟨0,0,4⟩ ⟨1,1,0⟩ ⟨2,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs110F.fits Hubs244F.fits Hubs004N.sound Hubs110F.sound Hubs244F.sound true 1 Joint.F980.selected Joint.F980.complete

end Seven.GateStar.Bank
