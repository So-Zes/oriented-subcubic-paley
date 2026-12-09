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
public import Draft.Parts.Tables.GateG1_10
public import Draft.Parts.Tables.GateG1_11

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover1_1594 : Covers (packedStencil 1 1594).kinds (packedStencil 1 1594).rules alpha1betaModes.m1594.bad := by
  have tmp : Covers (packedStencil 1 1594).kinds (packedStencil 1 1594).rules Seven.GateG1.B258 :=
    cover_of_table (ks := (packedStencil 1 1594).kinds) (rs := (packedStencil 1 1594).rules)
      (ws := Seven.GateG1.W258) (bad := Seven.GateG1.B258) (packedStencil 1 1594).tagged
      (RefereeRows.table (P:=(packedStencil 1 1594)) (M:=Seven.GateG1.P258) (words:=Seven.GateG1.W258) (bad:=Seven.GateG1.B258)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T258)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_1595 : Covers (packedStencil 1 1595).kinds (packedStencil 1 1595).rules alpha1betaModes.m1595.bad := by
  have tmp : Covers (packedStencil 1 1595).kinds (packedStencil 1 1595).rules Seven.GateG1.B271 :=
    cover_of_table (ks := (packedStencil 1 1595).kinds) (rs := (packedStencil 1 1595).rules)
      (ws := Seven.GateG1.W271) (bad := Seven.GateG1.B271) (packedStencil 1 1595).tagged
      (RefereeRows.table (P:=(packedStencil 1 1595)) (M:=Seven.GateG1.P271) (words:=Seven.GateG1.W271) (bad:=Seven.GateG1.B271)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T271)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_1602 : Covers (packedStencil 1 1602).kinds (packedStencil 1 1602).rules alpha1betaModes.m1602.bad := by
  have tmp : Covers (packedStencil 1 1602).kinds (packedStencil 1 1602).rules Seven.GateG1.B259 :=
    cover_of_table (ks := (packedStencil 1 1602).kinds) (rs := (packedStencil 1 1602).rules)
      (ws := Seven.GateG1.W259) (bad := Seven.GateG1.B259) (packedStencil 1 1602).tagged
      (RefereeRows.table (P:=(packedStencil 1 1602)) (M:=Seven.GateG1.P259) (words:=Seven.GateG1.W259) (bad:=Seven.GateG1.B259)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T259)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_1611 : Covers (packedStencil 1 1611).kinds (packedStencil 1 1611).rules alpha1betaModes.m1611.bad := by
  have tmp : Covers (packedStencil 1 1611).kinds (packedStencil 1 1611).rules Seven.GateG1.B283 :=
    cover_of_table (ks := (packedStencil 1 1611).kinds) (rs := (packedStencil 1 1611).rules)
      (ws := Seven.GateG1.W283) (bad := Seven.GateG1.B283) (packedStencil 1 1611).tagged
      (RefereeRows.table (P:=(packedStencil 1 1611)) (M:=Seven.GateG1.P283) (words:=Seven.GateG1.W283) (bad:=Seven.GateG1.B283)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T283)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 2 3 0x24).toArray) (by decide +kernel) w hw

theorem cover1_1622 : Covers (packedStencil 1 1622).kinds (packedStencil 1 1622).rules alpha1betaModes.m1622.bad := by
  have tmp : Covers (packedStencil 1 1622).kinds (packedStencil 1 1622).rules Seven.GateG1.B273 :=
    cover_of_table (ks := (packedStencil 1 1622).kinds) (rs := (packedStencil 1 1622).rules)
      (ws := Seven.GateG1.W273) (bad := Seven.GateG1.B273) (packedStencil 1 1622).tagged
      (RefereeRows.table (P:=(packedStencil 1 1622)) (M:=Seven.GateG1.P273) (words:=Seven.GateG1.W273) (bad:=Seven.GateG1.B273)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T273)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_1626 : Covers (packedStencil 1 1626).kinds (packedStencil 1 1626).rules alpha1betaModes.m1626.bad := by
  have tmp : Covers (packedStencil 1 1626).kinds (packedStencil 1 1626).rules Seven.GateG1.B281 :=
    cover_of_table (ks := (packedStencil 1 1626).kinds) (rs := (packedStencil 1 1626).rules)
      (ws := Seven.GateG1.W281) (bad := Seven.GateG1.B281) (packedStencil 1 1626).tagged
      (RefereeRows.table (P:=(packedStencil 1 1626)) (M:=Seven.GateG1.P281) (words:=Seven.GateG1.W281) (bad:=Seven.GateG1.B281)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T281)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
