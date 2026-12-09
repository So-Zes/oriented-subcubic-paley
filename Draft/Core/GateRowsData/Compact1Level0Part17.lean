module

public import Draft.Core.GateMirrorBank
public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart3
public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.alpha1betaModesPart5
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

theorem cover1_856 : Covers (packedStencil 1 856).kinds (packedStencil 1 856).rules alpha1betaModes.m856.bad := by
  have tmp : Covers (packedStencil 1 856).kinds (packedStencil 1 856).rules Seven.GateG1.B171 :=
    cover_of_table (ks := (packedStencil 1 856).kinds) (rs := (packedStencil 1 856).rules)
      (ws := Seven.GateG1.W171) (bad := Seven.GateG1.B171) (packedStencil 1 856).tagged
      (RefereeRows.table (P:=(packedStencil 1 856)) (M:=Seven.GateG1.P171) (words:=Seven.GateG1.W171) (bad:=Seven.GateG1.B171)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T171)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_858 : Covers (packedStencil 1 858).kinds (packedStencil 1 858).rules alpha1betaModes.m858.bad := by
  have tmp : Covers (packedStencil 1 858).kinds (packedStencil 1 858).rules Seven.GateG1.B173 :=
    cover_of_table (ks := (packedStencil 1 858).kinds) (rs := (packedStencil 1 858).rules)
      (ws := Seven.GateG1.W173) (bad := Seven.GateG1.B173) (packedStencil 1 858).tagged
      (RefereeRows.table (P:=(packedStencil 1 858)) (M:=Seven.GateG1.P173) (words:=Seven.GateG1.W173) (bad:=Seven.GateG1.B173)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T173)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_865 : Covers (packedStencil 1 865).kinds (packedStencil 1 865).rules alpha1betaModes.m865.bad := by
  have tmp : Covers (packedStencil 1 865).kinds (packedStencil 1 865).rules Seven.GateG1.B179 :=
    cover_of_table (ks := (packedStencil 1 865).kinds) (rs := (packedStencil 1 865).rules)
      (ws := Seven.GateG1.W179) (bad := Seven.GateG1.B179) (packedStencil 1 865).tagged
      (RefereeRows.table (P:=(packedStencil 1 865)) (M:=Seven.GateG1.P179) (words:=Seven.GateG1.W179) (bad:=Seven.GateG1.B179)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T179)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_866 : Covers (packedStencil 1 866).kinds (packedStencil 1 866).rules alpha1betaModes.m866.bad := by
  have tmp : Covers (packedStencil 1 866).kinds (packedStencil 1 866).rules Seven.GateG1.B226 :=
    cover_of_table (ks := (packedStencil 1 866).kinds) (rs := (packedStencil 1 866).rules)
      (ws := Seven.GateG1.W226) (bad := Seven.GateG1.B226) (packedStencil 1 866).tagged
      (RefereeRows.table (P:=(packedStencil 1 866)) (M:=Seven.GateG1.P226) (words:=Seven.GateG1.W226) (bad:=Seven.GateG1.B226)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T226)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_868 : Covers (packedStencil 1 868).kinds (packedStencil 1 868).rules alpha1betaModes.m868.bad := by
  have tmp : Covers (packedStencil 1 868).kinds (packedStencil 1 868).rules Seven.GateG1.B183 :=
    cover_of_table (ks := (packedStencil 1 868).kinds) (rs := (packedStencil 1 868).rules)
      (ws := Seven.GateG1.W183) (bad := Seven.GateG1.B183) (packedStencil 1 868).tagged
      (RefereeRows.table (P:=(packedStencil 1 868)) (M:=Seven.GateG1.P183) (words:=Seven.GateG1.W183) (bad:=Seven.GateG1.B183)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T183)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_874 : Covers (packedStencil 1 874).kinds (packedStencil 1 874).rules alpha1betaModes.m874.bad := by
  have tmp : Covers (packedStencil 1 874).kinds (packedStencil 1 874).rules Seven.GateG1.B185 :=
    cover_of_table (ks := (packedStencil 1 874).kinds) (rs := (packedStencil 1 874).rules)
      (ws := Seven.GateG1.W185) (bad := Seven.GateG1.B185) (packedStencil 1 874).tagged
      (RefereeRows.table (P:=(packedStencil 1 874)) (M:=Seven.GateG1.P185) (words:=Seven.GateG1.W185) (bad:=Seven.GateG1.B185)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T185)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
