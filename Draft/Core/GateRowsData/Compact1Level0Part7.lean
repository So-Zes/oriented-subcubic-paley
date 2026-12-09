module

public import Draft.Core.GateMirrorBank
public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart3
public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateSuppressedTable
public import Draft.Parts.Tables.GateG1_06
public import Draft.Parts.Tables.GateG1_07
public import Draft.Parts.Tables.GateG1_08

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover1_362 : Covers (packedStencil 1 362).kinds (packedStencil 1 362).rules alpha1betaModes.m362.bad := by
  have tmp : Covers (packedStencil 1 362).kinds (packedStencil 1 362).rules Seven.GateG1.B145 :=
    cover_of_table (ks := (packedStencil 1 362).kinds) (rs := (packedStencil 1 362).rules)
      (ws := Seven.GateG1.W145) (bad := Seven.GateG1.B145) (packedStencil 1 362).tagged
      (RefereeRows.table (P:=(packedStencil 1 362)) (M:=Seven.GateG1.P145) (words:=Seven.GateG1.W145) (bad:=Seven.GateG1.B145)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T145)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 4 12 0xba9876543210).toArray) (by decide +kernel) w hw

theorem cover1_363 : Covers (packedStencil 1 363).kinds (packedStencil 1 363).rules alpha1betaModes.m363.bad := by
  have tmp : Covers (packedStencil 1 363).kinds (packedStencil 1 363).rules Seven.GateG1.B132 :=
    cover_of_table (ks := (packedStencil 1 363).kinds) (rs := (packedStencil 1 363).rules)
      (ws := Seven.GateG1.W132) (bad := Seven.GateG1.B132) (packedStencil 1 363).tagged
      (RefereeRows.table (P:=(packedStencil 1 363)) (M:=Seven.GateG1.P132) (words:=Seven.GateG1.W132) (bad:=Seven.GateG1.B132)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T132)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 2 4 0xe4).toArray) (by decide +kernel) w hw

theorem cover1_366 : Covers (packedStencil 1 366).kinds (packedStencil 1 366).rules alpha1betaModes.m366.bad := by
  have tmp : Covers (packedStencil 1 366).kinds (packedStencil 1 366).rules Seven.GateG1.B159 :=
    cover_of_table (ks := (packedStencil 1 366).kinds) (rs := (packedStencil 1 366).rules)
      (ws := Seven.GateG1.W159) (bad := Seven.GateG1.B159) (packedStencil 1 366).tagged
      (RefereeRows.table (P:=(packedStencil 1 366)) (M:=Seven.GateG1.P159) (words:=Seven.GateG1.W159) (bad:=Seven.GateG1.B159)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T159)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 4 12 0xba9876543210).toArray) (by decide +kernel) w hw

theorem cover1_370 : Covers (packedStencil 1 370).kinds (packedStencil 1 370).rules alpha1betaModes.m370.bad := by
  have tmp : Covers (packedStencil 1 370).kinds (packedStencil 1 370).rules Seven.GateG1.B170 :=
    cover_of_table (ks := (packedStencil 1 370).kinds) (rs := (packedStencil 1 370).rules)
      (ws := Seven.GateG1.W170) (bad := Seven.GateG1.B170) (packedStencil 1 370).tagged
      (RefereeRows.table (P:=(packedStencil 1 370)) (M:=Seven.GateG1.P170) (words:=Seven.GateG1.W170) (bad:=Seven.GateG1.B170)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T170)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 2 3 0x24).toArray) (by decide +kernel) w hw

theorem cover1_372 : Covers (packedStencil 1 372).kinds (packedStencil 1 372).rules alpha1betaModes.m372.bad := by
  have tmp : Covers (packedStencil 1 372).kinds (packedStencil 1 372).rules Seven.GateG1.B172 :=
    cover_of_table (ks := (packedStencil 1 372).kinds) (rs := (packedStencil 1 372).rules)
      (ws := Seven.GateG1.W172) (bad := Seven.GateG1.B172) (packedStencil 1 372).tagged
      (RefereeRows.table (P:=(packedStencil 1 372)) (M:=Seven.GateG1.P172) (words:=Seven.GateG1.W172) (bad:=Seven.GateG1.B172)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T172)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_379 : Covers (packedStencil 1 379).kinds (packedStencil 1 379).rules alpha1betaModes.m379.bad := by
  have tmp : Covers (packedStencil 1 379).kinds (packedStencil 1 379).rules Seven.GateG1.B178 :=
    cover_of_table (ks := (packedStencil 1 379).kinds) (rs := (packedStencil 1 379).rules)
      (ws := Seven.GateG1.W178) (bad := Seven.GateG1.B178) (packedStencil 1 379).tagged
      (RefereeRows.table (P:=(packedStencil 1 379)) (M:=Seven.GateG1.P178) (words:=Seven.GateG1.W178) (bad:=Seven.GateG1.B178)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T178)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
