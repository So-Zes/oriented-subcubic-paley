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
public import Draft.Parts.Tables.GateG1_08
public import Draft.Parts.Tables.GateG1_09

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover1_409 : Covers (packedStencil 1 409).kinds (packedStencil 1 409).rules alpha1betaModes.m409.bad := by
  have tmp : Covers (packedStencil 1 409).kinds (packedStencil 1 409).rules Seven.GateG1.B192 :=
    cover_of_table (ks := (packedStencil 1 409).kinds) (rs := (packedStencil 1 409).rules)
      (ws := Seven.GateG1.W192) (bad := Seven.GateG1.B192) (packedStencil 1 409).tagged
      (RefereeRows.table (P:=(packedStencil 1 409)) (M:=Seven.GateG1.P192) (words:=Seven.GateG1.W192) (bad:=Seven.GateG1.B192)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T192)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_415 : Covers (packedStencil 1 415).kinds (packedStencil 1 415).rules alpha1betaModes.m415.bad := by
  have tmp : Covers (packedStencil 1 415).kinds (packedStencil 1 415).rules Seven.GateG1.B195 :=
    cover_of_table (ks := (packedStencil 1 415).kinds) (rs := (packedStencil 1 415).rules)
      (ws := Seven.GateG1.W195) (bad := Seven.GateG1.B195) (packedStencil 1 415).tagged
      (RefereeRows.table (P:=(packedStencil 1 415)) (M:=Seven.GateG1.P195) (words:=Seven.GateG1.W195) (bad:=Seven.GateG1.B195)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T195)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_417 : Covers (packedStencil 1 417).kinds (packedStencil 1 417).rules alpha1betaModes.m417.bad := by
  have tmp : Covers (packedStencil 1 417).kinds (packedStencil 1 417).rules Seven.GateG1.B200 :=
    cover_of_table (ks := (packedStencil 1 417).kinds) (rs := (packedStencil 1 417).rules)
      (ws := Seven.GateG1.W200) (bad := Seven.GateG1.B200) (packedStencil 1 417).tagged
      (RefereeRows.table (P:=(packedStencil 1 417)) (M:=Seven.GateG1.P200) (words:=Seven.GateG1.W200) (bad:=Seven.GateG1.B200)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T200)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_433 : Covers (packedStencil 1 433).kinds (packedStencil 1 433).rules alpha1betaModes.m433.bad := by
  have tmp : Covers (packedStencil 1 433).kinds (packedStencil 1 433).rules Seven.GateG1.B197 :=
    cover_of_table (ks := (packedStencil 1 433).kinds) (rs := (packedStencil 1 433).rules)
      (ws := Seven.GateG1.W197) (bad := Seven.GateG1.B197) (packedStencil 1 433).tagged
      (RefereeRows.table (P:=(packedStencil 1 433)) (M:=Seven.GateG1.P197) (words:=Seven.GateG1.W197) (bad:=Seven.GateG1.B197)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T197)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
