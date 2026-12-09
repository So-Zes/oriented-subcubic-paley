module

public import Draft.Core.GateMirrorBank
public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateSuppressedTable
public import Draft.Parts.Tables.GateG1_06
public import Draft.Parts.Tables.GateG1_07
public import Draft.Parts.Tables.GateG1_08
public import Draft.Parts.Tables.GateG1_09

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover1_818 : Covers (packedStencil 1 818).kinds (packedStencil 1 818).rules alpha1betaModes.m818.bad := by
  have tmp : Covers (packedStencil 1 818).kinds (packedStencil 1 818).rules Seven.GateG1.B217 :=
    cover_of_table (ks := (packedStencil 1 818).kinds) (rs := (packedStencil 1 818).rules)
      (ws := Seven.GateG1.W217) (bad := Seven.GateG1.B217) (packedStencil 1 818).tagged
      (RefereeRows.table (P:=(packedStencil 1 818)) (M:=Seven.GateG1.P217) (words:=Seven.GateG1.W217) (bad:=Seven.GateG1.B217)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T217)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_823 : Covers (packedStencil 1 823).kinds (packedStencil 1 823).rules alpha1betaModes.m823.bad := by
  have tmp : Covers (packedStencil 1 823).kinds (packedStencil 1 823).rules Seven.GateG1.B127 :=
    cover_of_table (ks := (packedStencil 1 823).kinds) (rs := (packedStencil 1 823).rules)
      (ws := Seven.GateG1.W127) (bad := Seven.GateG1.B127) (packedStencil 1 823).tagged
      (RefereeRows.table (P:=(packedStencil 1 823)) (M:=Seven.GateG1.P127) (words:=Seven.GateG1.W127) (bad:=Seven.GateG1.B127)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T127)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_824 : Covers (packedStencil 1 824).kinds (packedStencil 1 824).rules alpha1betaModes.m824.bad := by
  have tmp : Covers (packedStencil 1 824).kinds (packedStencil 1 824).rules Seven.GateG1.B141 :=
    cover_of_table (ks := (packedStencil 1 824).kinds) (rs := (packedStencil 1 824).rules)
      (ws := Seven.GateG1.W141) (bad := Seven.GateG1.B141) (packedStencil 1 824).tagged
      (RefereeRows.table (P:=(packedStencil 1 824)) (M:=Seven.GateG1.P141) (words:=Seven.GateG1.W141) (bad:=Seven.GateG1.B141)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T141)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_825 : Covers (packedStencil 1 825).kinds (packedStencil 1 825).rules alpha1betaModes.m825.bad := by
  have tmp : Covers (packedStencil 1 825).kinds (packedStencil 1 825).rules Seven.GateG1.B151 :=
    cover_of_table (ks := (packedStencil 1 825).kinds) (rs := (packedStencil 1 825).rules)
      (ws := Seven.GateG1.W151) (bad := Seven.GateG1.B151) (packedStencil 1 825).tagged
      (RefereeRows.table (P:=(packedStencil 1 825)) (M:=Seven.GateG1.P151) (words:=Seven.GateG1.W151) (bad:=Seven.GateG1.B151)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T151)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_826 : Covers (packedStencil 1 826).kinds (packedStencil 1 826).rules alpha1betaModes.m826.bad := by
  have tmp : Covers (packedStencil 1 826).kinds (packedStencil 1 826).rules Seven.GateG1.B155 :=
    cover_of_table (ks := (packedStencil 1 826).kinds) (rs := (packedStencil 1 826).rules)
      (ws := Seven.GateG1.W155) (bad := Seven.GateG1.B155) (packedStencil 1 826).tagged
      (RefereeRows.table (P:=(packedStencil 1 826)) (M:=Seven.GateG1.P155) (words:=Seven.GateG1.W155) (bad:=Seven.GateG1.B155)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T155)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_831 : Covers (packedStencil 1 831).kinds (packedStencil 1 831).rules alpha1betaModes.m831.bad := by
  have tmp : Covers (packedStencil 1 831).kinds (packedStencil 1 831).rules Seven.GateG1.B165 :=
    cover_of_table (ks := (packedStencil 1 831).kinds) (rs := (packedStencil 1 831).rules)
      (ws := Seven.GateG1.W165) (bad := Seven.GateG1.B165) (packedStencil 1 831).tagged
      (RefereeRows.table (P:=(packedStencil 1 831)) (M:=Seven.GateG1.P165) (words:=Seven.GateG1.W165) (bad:=Seven.GateG1.B165)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T165)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_832 : Covers (packedStencil 1 832).kinds (packedStencil 1 832).rules alpha1betaModes.m832.bad := by
  have tmp : Covers (packedStencil 1 832).kinds (packedStencil 1 832).rules Seven.GateG1.B169 :=
    cover_of_table (ks := (packedStencil 1 832).kinds) (rs := (packedStencil 1 832).rules)
      (ws := Seven.GateG1.W169) (bad := Seven.GateG1.B169) (packedStencil 1 832).tagged
      (RefereeRows.table (P:=(packedStencil 1 832)) (M:=Seven.GateG1.P169) (words:=Seven.GateG1.W169) (bad:=Seven.GateG1.B169)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T169)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_834 : Covers (packedStencil 1 834).kinds (packedStencil 1 834).rules alpha1betaModes.m834.bad := by
  have tmp : Covers (packedStencil 1 834).kinds (packedStencil 1 834).rules Seven.GateG1.B238 :=
    cover_of_table (ks := (packedStencil 1 834).kinds) (rs := (packedStencil 1 834).rules)
      (ws := Seven.GateG1.W238) (bad := Seven.GateG1.B238) (packedStencil 1 834).tagged
      (RefereeRows.table (P:=(packedStencil 1 834)) (M:=Seven.GateG1.P238) (words:=Seven.GateG1.W238) (bad:=Seven.GateG1.B238)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T238)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
