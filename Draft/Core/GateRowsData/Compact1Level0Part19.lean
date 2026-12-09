module

public import Draft.Core.GateMirrorBank
public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart3
public import Draft.Core.GateRowsData.alpha1betaModesPart4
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

theorem cover1_919 : Covers (packedStencil 1 919).kinds (packedStencil 1 919).rules alpha1betaModes.m919.bad := by
  have tmp : Covers (packedStencil 1 919).kinds (packedStencil 1 919).rules Seven.GateG1.B198 :=
    cover_of_table (ks := (packedStencil 1 919).kinds) (rs := (packedStencil 1 919).rules)
      (ws := Seven.GateG1.W198) (bad := Seven.GateG1.B198) (packedStencil 1 919).tagged
      (RefereeRows.table (P:=(packedStencil 1 919)) (M:=Seven.GateG1.P198) (words:=Seven.GateG1.W198) (bad:=Seven.GateG1.B198)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T198)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_921 : Covers (packedStencil 1 921).kinds (packedStencil 1 921).rules alpha1betaModes.m921.bad := by
  have tmp : Covers (packedStencil 1 921).kinds (packedStencil 1 921).rules Seven.GateG1.B203 :=
    cover_of_table (ks := (packedStencil 1 921).kinds) (rs := (packedStencil 1 921).rules)
      (ws := Seven.GateG1.W203) (bad := Seven.GateG1.B203) (packedStencil 1 921).tagged
      (RefereeRows.table (P:=(packedStencil 1 921)) (M:=Seven.GateG1.P203) (words:=Seven.GateG1.W203) (bad:=Seven.GateG1.B203)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T203)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_927 : Covers (packedStencil 1 927).kinds (packedStencil 1 927).rules alpha1betaModes.m927.bad := by
  have tmp : Covers (packedStencil 1 927).kinds (packedStencil 1 927).rules Seven.GateG1.B205 :=
    cover_of_table (ks := (packedStencil 1 927).kinds) (rs := (packedStencil 1 927).rules)
      (ws := Seven.GateG1.W205) (bad := Seven.GateG1.B205) (packedStencil 1 927).tagged
      (RefereeRows.table (P:=(packedStencil 1 927)) (M:=Seven.GateG1.P205) (words:=Seven.GateG1.W205) (bad:=Seven.GateG1.B205)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T205)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
