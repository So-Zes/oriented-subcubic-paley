module

public import Draft.Core.GateMirrorBank
public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart3
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateSuppressedTable
public import Draft.Parts.Tables.GateG1_06
public import Draft.Parts.Tables.GateG1_07
public import Draft.Parts.Tables.GateG1_08
public import Draft.Parts.Tables.GateG1_09

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover1_345 : Covers (packedStencil 1 345).kinds (packedStencil 1 345).rules alpha1betaModes.m345.bad := by
  have tmp : Covers (packedStencil 1 345).kinds (packedStencil 1 345).rules Seven.GateG1.B164 :=
    cover_of_table (ks := (packedStencil 1 345).kinds) (rs := (packedStencil 1 345).rules)
      (ws := Seven.GateG1.W164) (bad := Seven.GateG1.B164) (packedStencil 1 345).tagged
      (RefereeRows.table (P:=(packedStencil 1 345)) (M:=Seven.GateG1.P164) (words:=Seven.GateG1.W164) (bad:=Seven.GateG1.B164)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T164)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_346 : Covers (packedStencil 1 346).kinds (packedStencil 1 346).rules alpha1betaModes.m346.bad := by
  have tmp : Covers (packedStencil 1 346).kinds (packedStencil 1 346).rules Seven.GateG1.B168 :=
    cover_of_table (ks := (packedStencil 1 346).kinds) (rs := (packedStencil 1 346).rules)
      (ws := Seven.GateG1.W168) (bad := Seven.GateG1.B168) (packedStencil 1 346).tagged
      (RefereeRows.table (P:=(packedStencil 1 346)) (M:=Seven.GateG1.P168) (words:=Seven.GateG1.W168) (bad:=Seven.GateG1.B168)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T168)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_348 : Covers (packedStencil 1 348).kinds (packedStencil 1 348).rules alpha1betaModes.m348.bad := by
  have tmp : Covers (packedStencil 1 348).kinds (packedStencil 1 348).rules Seven.GateG1.B237 :=
    cover_of_table (ks := (packedStencil 1 348).kinds) (rs := (packedStencil 1 348).rules)
      (ws := Seven.GateG1.W237) (bad := Seven.GateG1.B237) (packedStencil 1 348).tagged
      (RefereeRows.table (P:=(packedStencil 1 348)) (M:=Seven.GateG1.P237) (words:=Seven.GateG1.W237) (bad:=Seven.GateG1.B237)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T237)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_353 : Covers (packedStencil 1 353).kinds (packedStencil 1 353).rules alpha1betaModes.m353.bad := by
  have tmp : Covers (packedStencil 1 353).kinds (packedStencil 1 353).rules Seven.GateG1.B136 :=
    cover_of_table (ks := (packedStencil 1 353).kinds) (rs := (packedStencil 1 353).rules)
      (ws := Seven.GateG1.W136) (bad := Seven.GateG1.B136) (packedStencil 1 353).tagged
      (RefereeRows.table (P:=(packedStencil 1 353)) (M:=Seven.GateG1.P136) (words:=Seven.GateG1.W136) (bad:=Seven.GateG1.B136)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T136)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 3 6 0x2c688).toArray) (by decide +kernel) w hw

theorem cover1_355 : Covers (packedStencil 1 355).kinds (packedStencil 1 355).rules alpha1betaModes.m355.bad := by
  have tmp : Covers (packedStencil 1 355).kinds (packedStencil 1 355).rules Seven.GateG1.B128 :=
    cover_of_table (ks := (packedStencil 1 355).kinds) (rs := (packedStencil 1 355).rules)
      (ws := Seven.GateG1.W128) (bad := Seven.GateG1.B128) (packedStencil 1 355).tagged
      (RefereeRows.table (P:=(packedStencil 1 355)) (M:=Seven.GateG1.P128) (words:=Seven.GateG1.W128) (bad:=Seven.GateG1.B128)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T128)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_356 : Covers (packedStencil 1 356).kinds (packedStencil 1 356).rules alpha1betaModes.m356.bad := by
  have tmp : Covers (packedStencil 1 356).kinds (packedStencil 1 356).rules Seven.GateG1.B142 :=
    cover_of_table (ks := (packedStencil 1 356).kinds) (rs := (packedStencil 1 356).rules)
      (ws := Seven.GateG1.W142) (bad := Seven.GateG1.B142) (packedStencil 1 356).tagged
      (RefereeRows.table (P:=(packedStencil 1 356)) (M:=Seven.GateG1.P142) (words:=Seven.GateG1.W142) (bad:=Seven.GateG1.B142)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T142)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 3 6 0x2c688).toArray) (by decide +kernel) w hw

theorem cover1_358 : Covers (packedStencil 1 358).kinds (packedStencil 1 358).rules alpha1betaModes.m358.bad := by
  have tmp : Covers (packedStencil 1 358).kinds (packedStencil 1 358).rules Seven.GateG1.B156 :=
    cover_of_table (ks := (packedStencil 1 358).kinds) (rs := (packedStencil 1 358).rules)
      (ws := Seven.GateG1.W156) (bad := Seven.GateG1.B156) (packedStencil 1 358).tagged
      (RefereeRows.table (P:=(packedStencil 1 358)) (M:=Seven.GateG1.P156) (words:=Seven.GateG1.W156) (bad:=Seven.GateG1.B156)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T156)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_361 : Covers (packedStencil 1 361).kinds (packedStencil 1 361).rules alpha1betaModes.m361.bad := by
  have tmp : Covers (packedStencil 1 361).kinds (packedStencil 1 361).rules Seven.GateG1.B130 :=
    cover_of_table (ks := (packedStencil 1 361).kinds) (rs := (packedStencil 1 361).rules)
      (ws := Seven.GateG1.W130) (bad := Seven.GateG1.B130) (packedStencil 1 361).tagged
      (RefereeRows.table (P:=(packedStencil 1 361)) (M:=Seven.GateG1.P130) (words:=Seven.GateG1.W130) (bad:=Seven.GateG1.B130)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T130)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 2 4 0xe4).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
