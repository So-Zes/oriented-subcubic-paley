module

public import Draft.Core.GateMirrorBank
public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart3
public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateSuppressedTable
public import Draft.Parts.Tables.GateG1_06
public import Draft.Parts.Tables.GateG1_07
public import Draft.Parts.Tables.GateG1_09

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover1_332 : Covers (packedStencil 1 332).kinds (packedStencil 1 332).rules alpha1betaModes.m332.bad := by
  have tmp : Covers (packedStencil 1 332).kinds (packedStencil 1 332).rules Seven.GateG1.B216 :=
    cover_of_table (ks := (packedStencil 1 332).kinds) (rs := (packedStencil 1 332).rules)
      (ws := Seven.GateG1.W216) (bad := Seven.GateG1.B216) (packedStencil 1 332).tagged
      (RefereeRows.table (P:=(packedStencil 1 332)) (M:=Seven.GateG1.P216) (words:=Seven.GateG1.W216) (bad:=Seven.GateG1.B216)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T216)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_337 : Covers (packedStencil 1 337).kinds (packedStencil 1 337).rules alpha1betaModes.m337.bad := by
  have tmp : Covers (packedStencil 1 337).kinds (packedStencil 1 337).rules Seven.GateG1.B126 :=
    cover_of_table (ks := (packedStencil 1 337).kinds) (rs := (packedStencil 1 337).rules)
      (ws := Seven.GateG1.W126) (bad := Seven.GateG1.B126) (packedStencil 1 337).tagged
      (RefereeRows.table (P:=(packedStencil 1 337)) (M:=Seven.GateG1.P126) (words:=Seven.GateG1.W126) (bad:=Seven.GateG1.B126)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T126)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_338 : Covers (packedStencil 1 338).kinds (packedStencil 1 338).rules alpha1betaModes.m338.bad := by
  have tmp : Covers (packedStencil 1 338).kinds (packedStencil 1 338).rules Seven.GateG1.B140 :=
    cover_of_table (ks := (packedStencil 1 338).kinds) (rs := (packedStencil 1 338).rules)
      (ws := Seven.GateG1.W140) (bad := Seven.GateG1.B140) (packedStencil 1 338).tagged
      (RefereeRows.table (P:=(packedStencil 1 338)) (M:=Seven.GateG1.P140) (words:=Seven.GateG1.W140) (bad:=Seven.GateG1.B140)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T140)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_339 : Covers (packedStencil 1 339).kinds (packedStencil 1 339).rules alpha1betaModes.m339.bad := by
  have tmp : Covers (packedStencil 1 339).kinds (packedStencil 1 339).rules Seven.GateG1.B150 :=
    cover_of_table (ks := (packedStencil 1 339).kinds) (rs := (packedStencil 1 339).rules)
      (ws := Seven.GateG1.W150) (bad := Seven.GateG1.B150) (packedStencil 1 339).tagged
      (RefereeRows.table (P:=(packedStencil 1 339)) (M:=Seven.GateG1.P150) (words:=Seven.GateG1.W150) (bad:=Seven.GateG1.B150)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T150)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 2 3 0x24).toArray) (by decide +kernel) w hw

theorem cover1_340 : Covers (packedStencil 1 340).kinds (packedStencil 1 340).rules alpha1betaModes.m340.bad := by
  have tmp : Covers (packedStencil 1 340).kinds (packedStencil 1 340).rules Seven.GateG1.B154 :=
    cover_of_table (ks := (packedStencil 1 340).kinds) (rs := (packedStencil 1 340).rules)
      (ws := Seven.GateG1.W154) (bad := Seven.GateG1.B154) (packedStencil 1 340).tagged
      (RefereeRows.table (P:=(packedStencil 1 340)) (M:=Seven.GateG1.P154) (words:=Seven.GateG1.W154) (bad:=Seven.GateG1.B154)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T154)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 4 12 0xba9876543210).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
