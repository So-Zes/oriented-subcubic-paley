module

public import Draft.Core.GateMirrorBank
public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart3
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

theorem cover1_702 : Covers (packedStencil 1 702).kinds (packedStencil 1 702).rules alpha1betaModes.m702.bad := by
  have tmp : Covers (packedStencil 1 702).kinds (packedStencil 1 702).rules Seven.GateG1.B286 :=
    cover_of_table (ks := (packedStencil 1 702).kinds) (rs := (packedStencil 1 702).rules)
      (ws := Seven.GateG1.W286) (bad := Seven.GateG1.B286) (packedStencil 1 702).tagged
      (RefereeRows.table (P:=(packedStencil 1 702)) (M:=Seven.GateG1.P286) (words:=Seven.GateG1.W286) (bad:=Seven.GateG1.B286)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T286)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
