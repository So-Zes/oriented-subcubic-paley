module

public import Draft.Core.GateMirrorBank
public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateSuppressedTable
public import Draft.Parts.Tables.GateG1_08

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover1_1108 : Covers (packedStencil 1 1108).kinds (packedStencil 1 1108).rules alpha1betaModes.m1108.bad := by
  have tmp : Covers (packedStencil 1 1108).kinds (packedStencil 1 1108).rules Seven.GateG1.B186 :=
    cover_of_table (ks := (packedStencil 1 1108).kinds) (rs := (packedStencil 1 1108).rules)
      (ws := Seven.GateG1.W186) (bad := Seven.GateG1.B186) (packedStencil 1 1108).tagged
      (RefereeRows.table (P:=(packedStencil 1 1108)) (M:=Seven.GateG1.P186) (words:=Seven.GateG1.W186) (bad:=Seven.GateG1.B186)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T186)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 6 36 0x8e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040).toArray) (by decide +kernel) w hw

theorem cover1_1116 : Covers (packedStencil 1 1116).kinds (packedStencil 1 1116).rules alpha1betaModes.m1116.bad := by
  have tmp : Covers (packedStencil 1 1116).kinds (packedStencil 1 1116).rules Seven.GateG1.B189 :=
    cover_of_table (ks := (packedStencil 1 1116).kinds) (rs := (packedStencil 1 1116).rules)
      (ws := Seven.GateG1.W189) (bad := Seven.GateG1.B189) (packedStencil 1 1116).tagged
      (RefereeRows.table (P:=(packedStencil 1 1116)) (M:=Seven.GateG1.P189) (words:=Seven.GateG1.W189) (bad:=Seven.GateG1.B189)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T189)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 7 60 0x76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 ++
      wordBlock 7 24 0xa74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
