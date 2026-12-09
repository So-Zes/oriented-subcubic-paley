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
public import Draft.Parts.Tables.GateG1_08
public import Draft.Parts.Tables.GateG1_09
public import Draft.Parts.Tables.GateG1_10

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover1_380 : Covers (packedStencil 1 380).kinds (packedStencil 1 380).rules alpha1betaModes.m380.bad := by
  have tmp : Covers (packedStencil 1 380).kinds (packedStencil 1 380).rules Seven.GateG1.B225 :=
    cover_of_table (ks := (packedStencil 1 380).kinds) (rs := (packedStencil 1 380).rules)
      (ws := Seven.GateG1.W225) (bad := Seven.GateG1.B225) (packedStencil 1 380).tagged
      (RefereeRows.table (P:=(packedStencil 1 380)) (M:=Seven.GateG1.P225) (words:=Seven.GateG1.W225) (bad:=Seven.GateG1.B225)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T225)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_382 : Covers (packedStencil 1 382).kinds (packedStencil 1 382).rules alpha1betaModes.m382.bad := by
  have tmp : Covers (packedStencil 1 382).kinds (packedStencil 1 382).rules Seven.GateG1.B182 :=
    cover_of_table (ks := (packedStencil 1 382).kinds) (rs := (packedStencil 1 382).rules)
      (ws := Seven.GateG1.W182) (bad := Seven.GateG1.B182) (packedStencil 1 382).tagged
      (RefereeRows.table (P:=(packedStencil 1 382)) (M:=Seven.GateG1.P182) (words:=Seven.GateG1.W182) (bad:=Seven.GateG1.B182)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T182)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_388 : Covers (packedStencil 1 388).kinds (packedStencil 1 388).rules alpha1betaModes.m388.bad := by
  have tmp : Covers (packedStencil 1 388).kinds (packedStencil 1 388).rules Seven.GateG1.B184 :=
    cover_of_table (ks := (packedStencil 1 388).kinds) (rs := (packedStencil 1 388).rules)
      (ws := Seven.GateG1.W184) (bad := Seven.GateG1.B184) (packedStencil 1 388).tagged
      (RefereeRows.table (P:=(packedStencil 1 388)) (M:=Seven.GateG1.P184) (words:=Seven.GateG1.W184) (bad:=Seven.GateG1.B184)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T184)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_390 : Covers (packedStencil 1 390).kinds (packedStencil 1 390).rules alpha1betaModes.m390.bad := by
  have tmp : Covers (packedStencil 1 390).kinds (packedStencil 1 390).rules Seven.GateG1.B187 :=
    cover_of_table (ks := (packedStencil 1 390).kinds) (rs := (packedStencil 1 390).rules)
      (ws := Seven.GateG1.W187) (bad := Seven.GateG1.B187) (packedStencil 1 390).tagged
      (RefereeRows.table (P:=(packedStencil 1 390)) (M:=Seven.GateG1.P187) (words:=Seven.GateG1.W187) (bad:=Seven.GateG1.B187)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T187)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 4 9 0x876543210).toArray) (by decide +kernel) w hw

theorem cover1_396 : Covers (packedStencil 1 396).kinds (packedStencil 1 396).rules alpha1betaModes.m396.bad := by
  have tmp : Covers (packedStencil 1 396).kinds (packedStencil 1 396).rules Seven.GateG1.B248 :=
    cover_of_table (ks := (packedStencil 1 396).kinds) (rs := (packedStencil 1 396).rules)
      (ws := Seven.GateG1.W248) (bad := Seven.GateG1.B248) (packedStencil 1 396).tagged
      (RefereeRows.table (P:=(packedStencil 1 396)) (M:=Seven.GateG1.P248) (words:=Seven.GateG1.W248) (bad:=Seven.GateG1.B248)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T248)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
