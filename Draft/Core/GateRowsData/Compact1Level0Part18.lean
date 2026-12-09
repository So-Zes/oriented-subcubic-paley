module

public import Draft.Core.GateMirrorBank
public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart3
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateSuppressedTable
public import Draft.Parts.Tables.GateG1_08
public import Draft.Parts.Tables.GateG1_09
public import Draft.Parts.Tables.GateG1_10

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover1_876 : Covers (packedStencil 1 876).kinds (packedStencil 1 876).rules alpha1betaModes.m876.bad := by
  have tmp : Covers (packedStencil 1 876).kinds (packedStencil 1 876).rules Seven.GateG1.B188 :=
    cover_of_table (ks := (packedStencil 1 876).kinds) (rs := (packedStencil 1 876).rules)
      (ws := Seven.GateG1.W188) (bad := Seven.GateG1.B188) (packedStencil 1 876).tagged
      (RefereeRows.table (P:=(packedStencil 1 876)) (M:=Seven.GateG1.P188) (words:=Seven.GateG1.W188) (bad:=Seven.GateG1.B188)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T188)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 4 10 0x9876543210).toArray) (by decide +kernel) w hw

theorem cover1_882 : Covers (packedStencil 1 882).kinds (packedStencil 1 882).rules alpha1betaModes.m882.bad := by
  have tmp : Covers (packedStencil 1 882).kinds (packedStencil 1 882).rules Seven.GateG1.B249 :=
    cover_of_table (ks := (packedStencil 1 882).kinds) (rs := (packedStencil 1 882).rules)
      (ws := Seven.GateG1.W249) (bad := Seven.GateG1.B249) (packedStencil 1 882).tagged
      (RefereeRows.table (P:=(packedStencil 1 882)) (M:=Seven.GateG1.P249) (words:=Seven.GateG1.W249) (bad:=Seven.GateG1.B249)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T249)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_895 : Covers (packedStencil 1 895).kinds (packedStencil 1 895).rules alpha1betaModes.m895.bad := by
  have tmp : Covers (packedStencil 1 895).kinds (packedStencil 1 895).rules Seven.GateG1.B193 :=
    cover_of_table (ks := (packedStencil 1 895).kinds) (rs := (packedStencil 1 895).rules)
      (ws := Seven.GateG1.W193) (bad := Seven.GateG1.B193) (packedStencil 1 895).tagged
      (RefereeRows.table (P:=(packedStencil 1 895)) (M:=Seven.GateG1.P193) (words:=Seven.GateG1.W193) (bad:=Seven.GateG1.B193)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T193)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_901 : Covers (packedStencil 1 901).kinds (packedStencil 1 901).rules alpha1betaModes.m901.bad := by
  have tmp : Covers (packedStencil 1 901).kinds (packedStencil 1 901).rules Seven.GateG1.B196 :=
    cover_of_table (ks := (packedStencil 1 901).kinds) (rs := (packedStencil 1 901).rules)
      (ws := Seven.GateG1.W196) (bad := Seven.GateG1.B196) (packedStencil 1 901).tagged
      (RefereeRows.table (P:=(packedStencil 1 901)) (M:=Seven.GateG1.P196) (words:=Seven.GateG1.W196) (bad:=Seven.GateG1.B196)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T196)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_903 : Covers (packedStencil 1 903).kinds (packedStencil 1 903).rules alpha1betaModes.m903.bad := by
  have tmp : Covers (packedStencil 1 903).kinds (packedStencil 1 903).rules Seven.GateG1.B201 :=
    cover_of_table (ks := (packedStencil 1 903).kinds) (rs := (packedStencil 1 903).rules)
      (ws := Seven.GateG1.W201) (bad := Seven.GateG1.B201) (packedStencil 1 903).tagged
      (RefereeRows.table (P:=(packedStencil 1 903)) (M:=Seven.GateG1.P201) (words:=Seven.GateG1.W201) (bad:=Seven.GateG1.B201)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T201)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
