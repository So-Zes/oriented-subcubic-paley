module

public import Draft.Core.GateMirrorBank
public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateSuppressedTable
public import Draft.Parts.Tables.GateG1_06
public import Draft.Parts.Tables.GateG1_07
public import Draft.Parts.Tables.GateG1_08
public import Draft.Parts.Tables.GateG1_09
public import Draft.Parts.Tables.GateG1_10

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover1_25 : Covers (packedStencil 1 25).kinds (packedStencil 1 25).rules alpha1betaModes.m25.bad := by
  have tmp : Covers (packedStencil 1 25).kinds (packedStencil 1 25).rules Seven.GateG1.B233 :=
    cover_of_table (ks := (packedStencil 1 25).kinds) (rs := (packedStencil 1 25).rules)
      (ws := Seven.GateG1.W233) (bad := Seven.GateG1.B233) (packedStencil 1 25).tagged
      (RefereeRows.table (P:=(packedStencil 1 25)) (M:=Seven.GateG1.P233) (words:=Seven.GateG1.W233) (bad:=Seven.GateG1.B233)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T233)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_26 : Covers (packedStencil 1 26).kinds (packedStencil 1 26).rules alpha1betaModes.m26.bad := by
  have tmp : Covers (packedStencil 1 26).kinds (packedStencil 1 26).rules Seven.GateG1.B260 :=
    cover_of_table (ks := (packedStencil 1 26).kinds) (rs := (packedStencil 1 26).rules)
      (ws := Seven.GateG1.W260) (bad := Seven.GateG1.B260) (packedStencil 1 26).tagged
      (RefereeRows.table (P:=(packedStencil 1 26)) (M:=Seven.GateG1.P260) (words:=Seven.GateG1.W260) (bad:=Seven.GateG1.B260)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T260)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_41 : Covers (packedStencil 1 41).kinds (packedStencil 1 41).rules alpha1betaModes.m41.bad := by
  have tmp : Covers (packedStencil 1 41).kinds (packedStencil 1 41).rules Seven.GateG1.B138 :=
    cover_of_table (ks := (packedStencil 1 41).kinds) (rs := (packedStencil 1 41).rules)
      (ws := Seven.GateG1.W138) (bad := Seven.GateG1.B138) (packedStencil 1 41).tagged
      (RefereeRows.table (P:=(packedStencil 1 41)) (M:=Seven.GateG1.P138) (words:=Seven.GateG1.W138) (bad:=Seven.GateG1.B138)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T138)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_43 : Covers (packedStencil 1 43).kinds (packedStencil 1 43).rules alpha1betaModes.m43.bad := by
  have tmp : Covers (packedStencil 1 43).kinds (packedStencil 1 43).rules Seven.GateG1.B152 :=
    cover_of_table (ks := (packedStencil 1 43).kinds) (rs := (packedStencil 1 43).rules)
      (ws := Seven.GateG1.W152) (bad := Seven.GateG1.B152) (packedStencil 1 43).tagged
      (RefereeRows.table (P:=(packedStencil 1 43)) (M:=Seven.GateG1.P152) (words:=Seven.GateG1.W152) (bad:=Seven.GateG1.B152)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T152)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_49 : Covers (packedStencil 1 49).kinds (packedStencil 1 49).rules alpha1betaModes.m49.bad := by
  have tmp : Covers (packedStencil 1 49).kinds (packedStencil 1 49).rules Seven.GateG1.B166 :=
    cover_of_table (ks := (packedStencil 1 49).kinds) (rs := (packedStencil 1 49).rules)
      (ws := Seven.GateG1.W166) (bad := Seven.GateG1.B166) (packedStencil 1 49).tagged
      (RefereeRows.table (P:=(packedStencil 1 49)) (M:=Seven.GateG1.P166) (words:=Seven.GateG1.W166) (bad:=Seven.GateG1.B166)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T166)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_51 : Covers (packedStencil 1 51).kinds (packedStencil 1 51).rules alpha1betaModes.m51.bad := by
  have tmp : Covers (packedStencil 1 51).kinds (packedStencil 1 51).rules Seven.GateG1.B235 :=
    cover_of_table (ks := (packedStencil 1 51).kinds) (rs := (packedStencil 1 51).rules)
      (ws := Seven.GateG1.W235) (bad := Seven.GateG1.B235) (packedStencil 1 51).tagged
      (RefereeRows.table (P:=(packedStencil 1 51)) (M:=Seven.GateG1.P235) (words:=Seven.GateG1.W235) (bad:=Seven.GateG1.B235)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T235)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_59 : Covers (packedStencil 1 59).kinds (packedStencil 1 59).rules alpha1betaModes.m59.bad := by
  have tmp : Covers (packedStencil 1 59).kinds (packedStencil 1 59).rules Seven.GateG1.B221 :=
    cover_of_table (ks := (packedStencil 1 59).kinds) (rs := (packedStencil 1 59).rules)
      (ws := Seven.GateG1.W221) (bad := Seven.GateG1.B221) (packedStencil 1 59).tagged
      (RefereeRows.table (P:=(packedStencil 1 59)) (M:=Seven.GateG1.P221) (words:=Seven.GateG1.W221) (bad:=Seven.GateG1.B221)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T221)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_62 : Covers (packedStencil 1 62).kinds (packedStencil 1 62).rules alpha1betaModes.m62.bad := by
  have tmp : Covers (packedStencil 1 62).kinds (packedStencil 1 62).rules Seven.GateG1.B262 :=
    cover_of_table (ks := (packedStencil 1 62).kinds) (rs := (packedStencil 1 62).rules)
      (ws := Seven.GateG1.W262) (bad := Seven.GateG1.B262) (packedStencil 1 62).tagged
      (RefereeRows.table (P:=(packedStencil 1 62)) (M:=Seven.GateG1.P262) (words:=Seven.GateG1.W262) (bad:=Seven.GateG1.B262)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T262)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_65 : Covers (packedStencil 1 65).kinds (packedStencil 1 65).rules alpha1betaModes.m65.bad := by
  have tmp : Covers (packedStencil 1 65).kinds (packedStencil 1 65).rules Seven.GateG1.B223 :=
    cover_of_table (ks := (packedStencil 1 65).kinds) (rs := (packedStencil 1 65).rules)
      (ws := Seven.GateG1.W223) (bad := Seven.GateG1.B223) (packedStencil 1 65).tagged
      (RefereeRows.table (P:=(packedStencil 1 65)) (M:=Seven.GateG1.P223) (words:=Seven.GateG1.W223) (bad:=Seven.GateG1.B223)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T223)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_67 : Covers (packedStencil 1 67).kinds (packedStencil 1 67).rules alpha1betaModes.m67.bad := by
  have tmp : Covers (packedStencil 1 67).kinds (packedStencil 1 67).rules Seven.GateG1.B180 :=
    cover_of_table (ks := (packedStencil 1 67).kinds) (rs := (packedStencil 1 67).rules)
      (ws := Seven.GateG1.W180) (bad := Seven.GateG1.B180) (packedStencil 1 67).tagged
      (RefereeRows.table (P:=(packedStencil 1 67)) (M:=Seven.GateG1.P180) (words:=Seven.GateG1.W180) (bad:=Seven.GateG1.B180)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T180)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_74 : Covers (packedStencil 1 74).kinds (packedStencil 1 74).rules alpha1betaModes.m74.bad := by
  have tmp : Covers (packedStencil 1 74).kinds (packedStencil 1 74).rules Seven.GateG1.B266 :=
    cover_of_table (ks := (packedStencil 1 74).kinds) (rs := (packedStencil 1 74).rules)
      (ws := Seven.GateG1.W266) (bad := Seven.GateG1.B266) (packedStencil 1 74).tagged
      (RefereeRows.table (P:=(packedStencil 1 74)) (M:=Seven.GateG1.P266) (words:=Seven.GateG1.W266) (bad:=Seven.GateG1.B266)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T266)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_78 : Covers (packedStencil 1 78).kinds (packedStencil 1 78).rules alpha1betaModes.m78.bad := by
  have tmp : Covers (packedStencil 1 78).kinds (packedStencil 1 78).rules Seven.GateG1.B274 :=
    cover_of_table (ks := (packedStencil 1 78).kinds) (rs := (packedStencil 1 78).rules)
      (ws := Seven.GateG1.W274) (bad := Seven.GateG1.B274) (packedStencil 1 78).tagged
      (RefereeRows.table (P:=(packedStencil 1 78)) (M:=Seven.GateG1.P274) (words:=Seven.GateG1.W274) (bad:=Seven.GateG1.B274)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T274)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
