module

public import Draft.Core.GateMirrorBank
public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.alpha1betaModesPart0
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

theorem cover1_1544 : Covers (packedStencil 1 1544).kinds (packedStencil 1 1544).rules alpha1betaModes.m1544.bad := by
  have tmp : Covers (packedStencil 1 1544).kinds (packedStencil 1 1544).rules Seven.GateG1.B230 :=
    cover_of_table (ks := (packedStencil 1 1544).kinds) (rs := (packedStencil 1 1544).rules)
      (ws := Seven.GateG1.W230) (bad := Seven.GateG1.B230) (packedStencil 1 1544).tagged
      (RefereeRows.table (P:=(packedStencil 1 1544)) (M:=Seven.GateG1.P230) (words:=Seven.GateG1.W230) (bad:=Seven.GateG1.B230)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T230)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_1546 : Covers (packedStencil 1 1546).kinds (packedStencil 1 1546).rules alpha1betaModes.m1546.bad := by
  have tmp : Covers (packedStencil 1 1546).kinds (packedStencil 1 1546).rules Seven.GateG1.B244 :=
    cover_of_table (ks := (packedStencil 1 1546).kinds) (rs := (packedStencil 1 1546).rules)
      (ws := Seven.GateG1.W244) (bad := Seven.GateG1.B244) (packedStencil 1 1546).tagged
      (RefereeRows.table (P:=(packedStencil 1 1546)) (M:=Seven.GateG1.P244) (words:=Seven.GateG1.W244) (bad:=Seven.GateG1.B244)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T244)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_1547 : Covers (packedStencil 1 1547).kinds (packedStencil 1 1547).rules alpha1betaModes.m1547.bad := by
  have tmp : Covers (packedStencil 1 1547).kinds (packedStencil 1 1547).rules Seven.GateG1.B265 :=
    cover_of_table (ks := (packedStencil 1 1547).kinds) (rs := (packedStencil 1 1547).rules)
      (ws := Seven.GateG1.W265) (bad := Seven.GateG1.B265) (packedStencil 1 1547).tagged
      (RefereeRows.table (P:=(packedStencil 1 1547)) (M:=Seven.GateG1.P265) (words:=Seven.GateG1.W265) (bad:=Seven.GateG1.B265)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T265)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_1552 : Covers (packedStencil 1 1552).kinds (packedStencil 1 1552).rules alpha1betaModes.m1552.bad := by
  have tmp : Covers (packedStencil 1 1552).kinds (packedStencil 1 1552).rules Seven.GateG1.B210 :=
    cover_of_table (ks := (packedStencil 1 1552).kinds) (rs := (packedStencil 1 1552).rules)
      (ws := Seven.GateG1.W210) (bad := Seven.GateG1.B210) (packedStencil 1 1552).tagged
      (RefereeRows.table (P:=(packedStencil 1 1552)) (M:=Seven.GateG1.P210) (words:=Seven.GateG1.W210) (bad:=Seven.GateG1.B210)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T210)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_1554 : Covers (packedStencil 1 1554).kinds (packedStencil 1 1554).rules alpha1betaModes.m1554.bad := by
  have tmp : Covers (packedStencil 1 1554).kinds (packedStencil 1 1554).rules Seven.GateG1.B245 :=
    cover_of_table (ks := (packedStencil 1 1554).kinds) (rs := (packedStencil 1 1554).rules)
      (ws := Seven.GateG1.W245) (bad := Seven.GateG1.B245) (packedStencil 1 1554).tagged
      (RefereeRows.table (P:=(packedStencil 1 1554)) (M:=Seven.GateG1.P245) (words:=Seven.GateG1.W245) (bad:=Seven.GateG1.B245)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T245)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_1560 : Covers (packedStencil 1 1560).kinds (packedStencil 1 1560).rules alpha1betaModes.m1560.bad := by
  have tmp : Covers (packedStencil 1 1560).kinds (packedStencil 1 1560).rules Seven.GateG1.B253 :=
    cover_of_table (ks := (packedStencil 1 1560).kinds) (rs := (packedStencil 1 1560).rules)
      (ws := Seven.GateG1.W253) (bad := Seven.GateG1.B253) (packedStencil 1 1560).tagged
      (RefereeRows.table (P:=(packedStencil 1 1560)) (M:=Seven.GateG1.P253) (words:=Seven.GateG1.W253) (bad:=Seven.GateG1.B253)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T253)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
