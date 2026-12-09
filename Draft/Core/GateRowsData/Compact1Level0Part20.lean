module

public import Draft.Core.GateMirrorBank
public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateSuppressedTable
public import Draft.Parts.Tables.GateG1_07
public import Draft.Parts.Tables.GateG1_08

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover1_1058 : Covers (packedStencil 1 1058).kinds (packedStencil 1 1058).rules alpha1betaModes.m1058.bad := by
  have tmp : Covers (packedStencil 1 1058).kinds (packedStencil 1 1058).rules Seven.GateG1.B144 :=
    cover_of_table (ks := (packedStencil 1 1058).kinds) (rs := (packedStencil 1 1058).rules)
      (ws := Seven.GateG1.W144) (bad := Seven.GateG1.B144) (packedStencil 1 1058).tagged
      (RefereeRows.table (P:=(packedStencil 1 1058)) (M:=Seven.GateG1.P144) (words:=Seven.GateG1.W144) (bad:=Seven.GateG1.B144)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T144)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 5 24 0xbdab49ca307b9ac5a928398a418820).toArray) (by decide +kernel) w hw

theorem cover1_1060 : Covers (packedStencil 1 1060).kinds (packedStencil 1 1060).rules alpha1betaModes.m1060.bad := by
  have tmp : Covers (packedStencil 1 1060).kinds (packedStencil 1 1060).rules Seven.GateG1.B158 :=
    cover_of_table (ks := (packedStencil 1 1060).kinds) (rs := (packedStencil 1 1060).rules)
      (ws := Seven.GateG1.W158) (bad := Seven.GateG1.B158) (packedStencil 1 1060).tagged
      (RefereeRows.table (P:=(packedStencil 1 1060)) (M:=Seven.GateG1.P158) (words:=Seven.GateG1.W158) (bad:=Seven.GateG1.B158)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T158)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 6 36 0x8e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040).toArray) (by decide +kernel) w hw

theorem cover1_1068 : Covers (packedStencil 1 1068).kinds (packedStencil 1 1068).rules alpha1betaModes.m1068.bad := by
  have tmp : Covers (packedStencil 1 1068).kinds (packedStencil 1 1068).rules Seven.GateG1.B161 :=
    cover_of_table (ks := (packedStencil 1 1068).kinds) (rs := (packedStencil 1 1068).rules)
      (ws := Seven.GateG1.W161) (bad := Seven.GateG1.B161) (packedStencil 1 1068).tagged
      (RefereeRows.table (P:=(packedStencil 1 1068)) (M:=Seven.GateG1.P161) (words:=Seven.GateG1.W161) (bad:=Seven.GateG1.B161)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T161)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 6 60 0xefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040).toArray) (by decide +kernel) w hw

theorem cover1_1074 : Covers (packedStencil 1 1074).kinds (packedStencil 1 1074).rules alpha1betaModes.m1074.bad := by
  have tmp : Covers (packedStencil 1 1074).kinds (packedStencil 1 1074).rules Seven.GateG1.B174 :=
    cover_of_table (ks := (packedStencil 1 1074).kinds) (rs := (packedStencil 1 1074).rules)
      (ws := Seven.GateG1.W174) (bad := Seven.GateG1.B174) (packedStencil 1 1074).tagged
      (RefereeRows.table (P:=(packedStencil 1 1074)) (M:=Seven.GateG1.P174) (words:=Seven.GateG1.W174) (bad:=Seven.GateG1.B174)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T174)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 7 60 0x76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 ++
      wordBlock 7 6 0x20c07ef9ebc).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
