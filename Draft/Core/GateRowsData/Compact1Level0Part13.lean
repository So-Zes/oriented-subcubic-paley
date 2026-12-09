module

public import Draft.Core.GateMirrorBank
public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart3
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateSuppressedTable
public import Draft.Parts.Tables.GateG1_10
public import Draft.Parts.Tables.GateG1_11

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover1_639 : Covers (packedStencil 1 639).kinds (packedStencil 1 639).rules alpha1betaModes.m639.bad := by
  have tmp : Covers (packedStencil 1 639).kinds (packedStencil 1 639).rules Seven.GateG1.B282 :=
    cover_of_table (ks := (packedStencil 1 639).kinds) (rs := (packedStencil 1 639).rules)
      (ws := Seven.GateG1.W282) (bad := Seven.GateG1.B282) (packedStencil 1 639).tagged
      (RefereeRows.table (P:=(packedStencil 1 639)) (M:=Seven.GateG1.P282) (words:=Seven.GateG1.W282) (bad:=Seven.GateG1.B282)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T282)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 4 12 0xba9876543210).toArray) (by decide +kernel) w hw

theorem cover1_650 : Covers (packedStencil 1 650).kinds (packedStencil 1 650).rules alpha1betaModes.m650.bad := by
  have tmp : Covers (packedStencil 1 650).kinds (packedStencil 1 650).rules Seven.GateG1.B272 :=
    cover_of_table (ks := (packedStencil 1 650).kinds) (rs := (packedStencil 1 650).rules)
      (ws := Seven.GateG1.W272) (bad := Seven.GateG1.B272) (packedStencil 1 650).tagged
      (RefereeRows.table (P:=(packedStencil 1 650)) (M:=Seven.GateG1.P272) (words:=Seven.GateG1.W272) (bad:=Seven.GateG1.B272)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T272)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_654 : Covers (packedStencil 1 654).kinds (packedStencil 1 654).rules alpha1betaModes.m654.bad := by
  have tmp : Covers (packedStencil 1 654).kinds (packedStencil 1 654).rules Seven.GateG1.B280 :=
    cover_of_table (ks := (packedStencil 1 654).kinds) (rs := (packedStencil 1 654).rules)
      (ws := Seven.GateG1.W280) (bad := Seven.GateG1.B280) (packedStencil 1 654).tagged
      (RefereeRows.table (P:=(packedStencil 1 654)) (M:=Seven.GateG1.P280) (words:=Seven.GateG1.W280) (bad:=Seven.GateG1.B280)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T280)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_666 : Covers (packedStencil 1 666).kinds (packedStencil 1 666).rules alpha1betaModes.m666.bad := by
  have tmp : Covers (packedStencil 1 666).kinds (packedStencil 1 666).rules Seven.GateG1.B284 :=
    cover_of_table (ks := (packedStencil 1 666).kinds) (rs := (packedStencil 1 666).rules)
      (ws := Seven.GateG1.W284) (bad := Seven.GateG1.B284) (packedStencil 1 666).tagged
      (RefereeRows.table (P:=(packedStencil 1 666)) (M:=Seven.GateG1.P284) (words:=Seven.GateG1.W284) (bad:=Seven.GateG1.B284)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T284)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
