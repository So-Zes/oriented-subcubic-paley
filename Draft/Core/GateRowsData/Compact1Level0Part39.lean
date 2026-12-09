module

public import Draft.Core.GateMirrorBank
public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateSuppressedTable
public import Draft.Parts.Tables.GateG1_11

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover1_1638 : Covers (packedStencil 1 1638).kinds (packedStencil 1 1638).rules alpha1betaModes.m1638.bad := by
  have tmp : Covers (packedStencil 1 1638).kinds (packedStencil 1 1638).rules Seven.GateG1.B285 :=
    cover_of_table (ks := (packedStencil 1 1638).kinds) (rs := (packedStencil 1 1638).rules)
      (ws := Seven.GateG1.W285) (bad := Seven.GateG1.B285) (packedStencil 1 1638).tagged
      (RefereeRows.table (P:=(packedStencil 1 1638)) (M:=Seven.GateG1.P285) (words:=Seven.GateG1.W285) (bad:=Seven.GateG1.B285)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T285)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_1674 : Covers (packedStencil 1 1674).kinds (packedStencil 1 1674).rules alpha1betaModes.m1674.bad := by
  have tmp : Covers (packedStencil 1 1674).kinds (packedStencil 1 1674).rules Seven.GateG1.B287 :=
    cover_of_table (ks := (packedStencil 1 1674).kinds) (rs := (packedStencil 1 1674).rules)
      (ws := Seven.GateG1.W287) (bad := Seven.GateG1.B287) (packedStencil 1 1674).tagged
      (RefereeRows.table (P:=(packedStencil 1 1674)) (M:=Seven.GateG1.P287) (words:=Seven.GateG1.W287) (bad:=Seven.GateG1.B287)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T287)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
