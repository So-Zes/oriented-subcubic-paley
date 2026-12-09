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
public import Draft.Parts.Tables.GateG1_10

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover1_146 : Covers (packedStencil 1 146).kinds (packedStencil 1 146).rules alpha1betaModes.m146.bad := by
  have tmp : Covers (packedStencil 1 146).kinds (packedStencil 1 146).rules Seven.GateG1.B224 :=
    cover_of_table (ks := (packedStencil 1 146).kinds) (rs := (packedStencil 1 146).rules)
      (ws := Seven.GateG1.W224) (bad := Seven.GateG1.B224) (packedStencil 1 146).tagged
      (RefereeRows.table (P:=(packedStencil 1 146)) (M:=Seven.GateG1.P224) (words:=Seven.GateG1.W224) (bad:=Seven.GateG1.B224)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T224)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_148 : Covers (packedStencil 1 148).kinds (packedStencil 1 148).rules alpha1betaModes.m148.bad := by
  have tmp : Covers (packedStencil 1 148).kinds (packedStencil 1 148).rules Seven.GateG1.B181 :=
    cover_of_table (ks := (packedStencil 1 148).kinds) (rs := (packedStencil 1 148).rules)
      (ws := Seven.GateG1.W181) (bad := Seven.GateG1.B181) (packedStencil 1 148).tagged
      (RefereeRows.table (P:=(packedStencil 1 148)) (M:=Seven.GateG1.P181) (words:=Seven.GateG1.W181) (bad:=Seven.GateG1.B181)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T181)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_150 : Covers (packedStencil 1 150).kinds (packedStencil 1 150).rules alpha1betaModes.m150.bad := by
  have tmp : Covers (packedStencil 1 150).kinds (packedStencil 1 150).rules Seven.GateG1.B240 :=
    cover_of_table (ks := (packedStencil 1 150).kinds) (rs := (packedStencil 1 150).rules)
      (ws := Seven.GateG1.W240) (bad := Seven.GateG1.B240) (packedStencil 1 150).tagged
      (RefereeRows.table (P:=(packedStencil 1 150)) (M:=Seven.GateG1.P240) (words:=Seven.GateG1.W240) (bad:=Seven.GateG1.B240)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T240)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_154 : Covers (packedStencil 1 154).kinds (packedStencil 1 154).rules alpha1betaModes.m154.bad := by
  have tmp : Covers (packedStencil 1 154).kinds (packedStencil 1 154).rules Seven.GateG1.B246 :=
    cover_of_table (ks := (packedStencil 1 154).kinds) (rs := (packedStencil 1 154).rules)
      (ws := Seven.GateG1.W246) (bad := Seven.GateG1.B246) (packedStencil 1 154).tagged
      (RefereeRows.table (P:=(packedStencil 1 154)) (M:=Seven.GateG1.P246) (words:=Seven.GateG1.W246) (bad:=Seven.GateG1.B246)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T246)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_155 : Covers (packedStencil 1 155).kinds (packedStencil 1 155).rules alpha1betaModes.m155.bad := by
  have tmp : Covers (packedStencil 1 155).kinds (packedStencil 1 155).rules Seven.GateG1.B267 :=
    cover_of_table (ks := (packedStencil 1 155).kinds) (rs := (packedStencil 1 155).rules)
      (ws := Seven.GateG1.W267) (bad := Seven.GateG1.B267) (packedStencil 1 155).tagged
      (RefereeRows.table (P:=(packedStencil 1 155)) (M:=Seven.GateG1.P267) (words:=Seven.GateG1.W267) (bad:=Seven.GateG1.B267)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T267)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_156 : Covers (packedStencil 1 156).kinds (packedStencil 1 156).rules alpha1betaModes.m156.bad := by
  have tmp : Covers (packedStencil 1 156).kinds (packedStencil 1 156).rules Seven.GateG1.B247 :=
    cover_of_table (ks := (packedStencil 1 156).kinds) (rs := (packedStencil 1 156).rules)
      (ws := Seven.GateG1.W247) (bad := Seven.GateG1.B247) (packedStencil 1 156).tagged
      (RefereeRows.table (P:=(packedStencil 1 156)) (M:=Seven.GateG1.P247) (words:=Seven.GateG1.W247) (bad:=Seven.GateG1.B247)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T247)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_159 : Covers (packedStencil 1 159).kinds (packedStencil 1 159).rules alpha1betaModes.m159.bad := by
  have tmp : Covers (packedStencil 1 159).kinds (packedStencil 1 159).rules Seven.GateG1.B275 :=
    cover_of_table (ks := (packedStencil 1 159).kinds) (rs := (packedStencil 1 159).rules)
      (ws := Seven.GateG1.W275) (bad := Seven.GateG1.B275) (packedStencil 1 159).tagged
      (RefereeRows.table (P:=(packedStencil 1 159)) (M:=Seven.GateG1.P275) (words:=Seven.GateG1.W275) (bad:=Seven.GateG1.B275)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T275)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_175 : Covers (packedStencil 1 175).kinds (packedStencil 1 175).rules alpha1betaModes.m175.bad := by
  have tmp : Covers (packedStencil 1 175).kinds (packedStencil 1 175).rules Seven.GateG1.B190 :=
    cover_of_table (ks := (packedStencil 1 175).kinds) (rs := (packedStencil 1 175).rules)
      (ws := Seven.GateG1.W190) (bad := Seven.GateG1.B190) (packedStencil 1 175).tagged
      (RefereeRows.table (P:=(packedStencil 1 175)) (M:=Seven.GateG1.P190) (words:=Seven.GateG1.W190) (bad:=Seven.GateG1.B190)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T190)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_177 : Covers (packedStencil 1 177).kinds (packedStencil 1 177).rules alpha1betaModes.m177.bad := by
  have tmp : Covers (packedStencil 1 177).kinds (packedStencil 1 177).rules Seven.GateG1.B241 :=
    cover_of_table (ks := (packedStencil 1 177).kinds) (rs := (packedStencil 1 177).rules)
      (ws := Seven.GateG1.W241) (bad := Seven.GateG1.B241) (packedStencil 1 177).tagged
      (RefereeRows.table (P:=(packedStencil 1 177)) (M:=Seven.GateG1.P241) (words:=Seven.GateG1.W241) (bad:=Seven.GateG1.B241)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T241)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_182 : Covers (packedStencil 1 182).kinds (packedStencil 1 182).rules alpha1betaModes.m182.bad := by
  have tmp : Covers (packedStencil 1 182).kinds (packedStencil 1 182).rules Seven.GateG1.B268 :=
    cover_of_table (ks := (packedStencil 1 182).kinds) (rs := (packedStencil 1 182).rules)
      (ws := Seven.GateG1.W268) (bad := Seven.GateG1.B268) (packedStencil 1 182).tagged
      (RefereeRows.table (P:=(packedStencil 1 182)) (M:=Seven.GateG1.P268) (words:=Seven.GateG1.W268) (bad:=Seven.GateG1.B268)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T268)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_183 : Covers (packedStencil 1 183).kinds (packedStencil 1 183).rules alpha1betaModes.m183.bad := by
  have tmp : Covers (packedStencil 1 183).kinds (packedStencil 1 183).rules Seven.GateG1.B250 :=
    cover_of_table (ks := (packedStencil 1 183).kinds) (rs := (packedStencil 1 183).rules)
      (ws := Seven.GateG1.W250) (bad := Seven.GateG1.B250) (packedStencil 1 183).tagged
      (RefereeRows.table (P:=(packedStencil 1 183)) (M:=Seven.GateG1.P250) (words:=Seven.GateG1.W250) (bad:=Seven.GateG1.B250)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T250)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_186 : Covers (packedStencil 1 186).kinds (packedStencil 1 186).rules alpha1betaModes.m186.bad := by
  have tmp : Covers (packedStencil 1 186).kinds (packedStencil 1 186).rules Seven.GateG1.B276 :=
    cover_of_table (ks := (packedStencil 1 186).kinds) (rs := (packedStencil 1 186).rules)
      (ws := Seven.GateG1.W276) (bad := Seven.GateG1.B276) (packedStencil 1 186).tagged
      (RefereeRows.table (P:=(packedStencil 1 186)) (M:=Seven.GateG1.P276) (words:=Seven.GateG1.W276) (bad:=Seven.GateG1.B276)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T276)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
