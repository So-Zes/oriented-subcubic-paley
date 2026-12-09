module

public import Draft.Core.GateMirrorBank
public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateSuppressedTable
public import Draft.Parts.Tables.GateG1_09
public import Draft.Parts.Tables.GateG1_10

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover1_575 : Covers (packedStencil 1 575).kinds (packedStencil 1 575).rules alpha1betaModes.m575.bad := by
  have tmp : Covers (packedStencil 1 575).kinds (packedStencil 1 575).rules Seven.GateG1.B264 :=
    cover_of_table (ks := (packedStencil 1 575).kinds) (rs := (packedStencil 1 575).rules)
      (ws := Seven.GateG1.W264) (bad := Seven.GateG1.B264) (packedStencil 1 575).tagged
      (RefereeRows.table (P:=(packedStencil 1 575)) (M:=Seven.GateG1.P264) (words:=Seven.GateG1.W264) (bad:=Seven.GateG1.B264)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T264)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 4 9 0x876543210).toArray) (by decide +kernel) w hw

theorem cover1_580 : Covers (packedStencil 1 580).kinds (packedStencil 1 580).rules alpha1betaModes.m580.bad := by
  have tmp : Covers (packedStencil 1 580).kinds (packedStencil 1 580).rules Seven.GateG1.B206 :=
    cover_of_table (ks := (packedStencil 1 580).kinds) (rs := (packedStencil 1 580).rules)
      (ws := Seven.GateG1.W206) (bad := Seven.GateG1.B206) (packedStencil 1 580).tagged
      (RefereeRows.table (P:=(packedStencil 1 580)) (M:=Seven.GateG1.P206) (words:=Seven.GateG1.W206) (bad:=Seven.GateG1.B206)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T206)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 5 25 0x18bdab49ca307b9ac5a928398a418820).toArray) (by decide +kernel) w hw

theorem cover1_582 : Covers (packedStencil 1 582).kinds (packedStencil 1 582).rules alpha1betaModes.m582.bad := by
  have tmp : Covers (packedStencil 1 582).kinds (packedStencil 1 582).rules Seven.GateG1.B243 :=
    cover_of_table (ks := (packedStencil 1 582).kinds) (rs := (packedStencil 1 582).rules)
      (ws := Seven.GateG1.W243) (bad := Seven.GateG1.B243) (packedStencil 1 582).tagged
      (RefereeRows.table (P:=(packedStencil 1 582)) (M:=Seven.GateG1.P243) (words:=Seven.GateG1.W243) (bad:=Seven.GateG1.B243)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T243)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 4 12 0xba9876543210).toArray) (by decide +kernel) w hw

theorem cover1_588 : Covers (packedStencil 1 588).kinds (packedStencil 1 588).rules alpha1betaModes.m588.bad := by
  have tmp : Covers (packedStencil 1 588).kinds (packedStencil 1 588).rules Seven.GateG1.B251 :=
    cover_of_table (ks := (packedStencil 1 588).kinds) (rs := (packedStencil 1 588).rules)
      (ws := Seven.GateG1.W251) (bad := Seven.GateG1.B251) (packedStencil 1 588).tagged
      (RefereeRows.table (P:=(packedStencil 1 588)) (M:=Seven.GateG1.P251) (words:=Seven.GateG1.W251) (bad:=Seven.GateG1.B251)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T251)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 2 3 0x24).toArray) (by decide +kernel) w hw

theorem cover1_591 : Covers (packedStencil 1 591).kinds (packedStencil 1 591).rules alpha1betaModes.m591.bad := by
  have tmp : Covers (packedStencil 1 591).kinds (packedStencil 1 591).rules Seven.GateG1.B277 :=
    cover_of_table (ks := (packedStencil 1 591).kinds) (rs := (packedStencil 1 591).rules)
      (ws := Seven.GateG1.W277) (bad := Seven.GateG1.B277) (packedStencil 1 591).tagged
      (RefereeRows.table (P:=(packedStencil 1 591)) (M:=Seven.GateG1.P277) (words:=Seven.GateG1.W277) (bad:=Seven.GateG1.B277)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T277)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 4 15 0xedcba9876543210).toArray) (by decide +kernel) w hw

theorem cover1_596 : Covers (packedStencil 1 596).kinds (packedStencil 1 596).rules alpha1betaModes.m596.bad := by
  have tmp : Covers (packedStencil 1 596).kinds (packedStencil 1 596).rules Seven.GateG1.B229 :=
    cover_of_table (ks := (packedStencil 1 596).kinds) (rs := (packedStencil 1 596).rules)
      (ws := Seven.GateG1.W229) (bad := Seven.GateG1.B229) (packedStencil 1 596).tagged
      (RefereeRows.table (P:=(packedStencil 1 596)) (M:=Seven.GateG1.P229) (words:=Seven.GateG1.W229) (bad:=Seven.GateG1.B229)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T229)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 4 12 0xba9876543210).toArray) (by decide +kernel) w hw

theorem cover1_598 : Covers (packedStencil 1 598).kinds (packedStencil 1 598).rules alpha1betaModes.m598.bad := by
  have tmp : Covers (packedStencil 1 598).kinds (packedStencil 1 598).rules Seven.GateG1.B207 :=
    cover_of_table (ks := (packedStencil 1 598).kinds) (rs := (packedStencil 1 598).rules)
      (ws := Seven.GateG1.W207) (bad := Seven.GateG1.B207) (packedStencil 1 598).tagged
      (RefereeRows.table (P:=(packedStencil 1 598)) (M:=Seven.GateG1.P207) (words:=Seven.GateG1.W207) (bad:=Seven.GateG1.B207)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T207)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 5 18 0x2307b9ac5a928398a418820).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
