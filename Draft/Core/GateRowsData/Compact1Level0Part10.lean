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
public import Draft.Parts.Tables.GateG1_09
public import Draft.Parts.Tables.GateG1_10

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover1_435 : Covers (packedStencil 1 435).kinds (packedStencil 1 435).rules alpha1betaModes.m435.bad := by
  have tmp : Covers (packedStencil 1 435).kinds (packedStencil 1 435).rules Seven.GateG1.B202 :=
    cover_of_table (ks := (packedStencil 1 435).kinds) (rs := (packedStencil 1 435).rules)
      (ws := Seven.GateG1.W202) (bad := Seven.GateG1.B202) (packedStencil 1 435).tagged
      (RefereeRows.table (P:=(packedStencil 1 435)) (M:=Seven.GateG1.P202) (words:=Seven.GateG1.W202) (bad:=Seven.GateG1.B202)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T202)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_441 : Covers (packedStencil 1 441).kinds (packedStencil 1 441).rules alpha1betaModes.m441.bad := by
  have tmp : Covers (packedStencil 1 441).kinds (packedStencil 1 441).rules Seven.GateG1.B204 :=
    cover_of_table (ks := (packedStencil 1 441).kinds) (rs := (packedStencil 1 441).rules)
      (ws := Seven.GateG1.W204) (bad := Seven.GateG1.B204) (packedStencil 1 441).tagged
      (RefereeRows.table (P:=(packedStencil 1 441)) (M:=Seven.GateG1.P204) (words:=Seven.GateG1.W204) (bad:=Seven.GateG1.B204)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T204)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_572 : Covers (packedStencil 1 572).kinds (packedStencil 1 572).rules alpha1betaModes.m572.bad := by
  have tmp : Covers (packedStencil 1 572).kinds (packedStencil 1 572).rules Seven.GateG1.B228 :=
    cover_of_table (ks := (packedStencil 1 572).kinds) (rs := (packedStencil 1 572).rules)
      (ws := Seven.GateG1.W228) (bad := Seven.GateG1.B228) (packedStencil 1 572).tagged
      (RefereeRows.table (P:=(packedStencil 1 572)) (M:=Seven.GateG1.P228) (words:=Seven.GateG1.W228) (bad:=Seven.GateG1.B228)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T228)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_574 : Covers (packedStencil 1 574).kinds (packedStencil 1 574).rules alpha1betaModes.m574.bad := by
  have tmp : Covers (packedStencil 1 574).kinds (packedStencil 1 574).rules Seven.GateG1.B242 :=
    cover_of_table (ks := (packedStencil 1 574).kinds) (rs := (packedStencil 1 574).rules)
      (ws := Seven.GateG1.W242) (bad := Seven.GateG1.B242) (packedStencil 1 574).tagged
      (RefereeRows.table (P:=(packedStencil 1 574)) (M:=Seven.GateG1.P242) (words:=Seven.GateG1.W242) (bad:=Seven.GateG1.B242)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T242)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
