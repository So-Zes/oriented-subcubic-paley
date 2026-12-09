module

public import Draft.Core.GateMirrorBank
public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart3
public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateSuppressedTable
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

theorem cover1_123 : Covers (packedStencil 1 123).kinds (packedStencil 1 123).rules alpha1betaModes.m123.bad := by
  have tmp : Covers (packedStencil 1 123).kinds (packedStencil 1 123).rules Seven.GateG1.B149 :=
    cover_of_table (ks := (packedStencil 1 123).kinds) (rs := (packedStencil 1 123).rules)
      (ws := Seven.GateG1.W149) (bad := Seven.GateG1.B149) (packedStencil 1 123).tagged
      (RefereeRows.table (P:=(packedStencil 1 123)) (M:=Seven.GateG1.P149) (words:=Seven.GateG1.W149) (bad:=Seven.GateG1.B149)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T149)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_124 : Covers (packedStencil 1 124).kinds (packedStencil 1 124).rules alpha1betaModes.m124.bad := by
  have tmp : Covers (packedStencil 1 124).kinds (packedStencil 1 124).rules Seven.GateG1.B153 :=
    cover_of_table (ks := (packedStencil 1 124).kinds) (rs := (packedStencil 1 124).rules)
      (ws := Seven.GateG1.W153) (bad := Seven.GateG1.B153) (packedStencil 1 124).tagged
      (RefereeRows.table (P:=(packedStencil 1 124)) (M:=Seven.GateG1.P153) (words:=Seven.GateG1.W153) (bad:=Seven.GateG1.B153)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T153)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_128 : Covers (packedStencil 1 128).kinds (packedStencil 1 128).rules alpha1betaModes.m128.bad := by
  have tmp : Covers (packedStencil 1 128).kinds (packedStencil 1 128).rules Seven.GateG1.B219 :=
    cover_of_table (ks := (packedStencil 1 128).kinds) (rs := (packedStencil 1 128).rules)
      (ws := Seven.GateG1.W219) (bad := Seven.GateG1.B219) (packedStencil 1 128).tagged
      (RefereeRows.table (P:=(packedStencil 1 128)) (M:=Seven.GateG1.P219) (words:=Seven.GateG1.W219) (bad:=Seven.GateG1.B219)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T219)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_129 : Covers (packedStencil 1 129).kinds (packedStencil 1 129).rules alpha1betaModes.m129.bad := by
  have tmp : Covers (packedStencil 1 129).kinds (packedStencil 1 129).rules Seven.GateG1.B163 :=
    cover_of_table (ks := (packedStencil 1 129).kinds) (rs := (packedStencil 1 129).rules)
      (ws := Seven.GateG1.W163) (bad := Seven.GateG1.B163) (packedStencil 1 129).tagged
      (RefereeRows.table (P:=(packedStencil 1 129)) (M:=Seven.GateG1.P163) (words:=Seven.GateG1.W163) (bad:=Seven.GateG1.B163)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T163)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_130 : Covers (packedStencil 1 130).kinds (packedStencil 1 130).rules alpha1betaModes.m130.bad := by
  have tmp : Covers (packedStencil 1 130).kinds (packedStencil 1 130).rules Seven.GateG1.B167 :=
    cover_of_table (ks := (packedStencil 1 130).kinds) (rs := (packedStencil 1 130).rules)
      (ws := Seven.GateG1.W167) (bad := Seven.GateG1.B167) (packedStencil 1 130).tagged
      (RefereeRows.table (P:=(packedStencil 1 130)) (M:=Seven.GateG1.P167) (words:=Seven.GateG1.W167) (bad:=Seven.GateG1.B167)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T167)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_132 : Covers (packedStencil 1 132).kinds (packedStencil 1 132).rules alpha1betaModes.m132.bad := by
  have tmp : Covers (packedStencil 1 132).kinds (packedStencil 1 132).rules Seven.GateG1.B236 :=
    cover_of_table (ks := (packedStencil 1 132).kinds) (rs := (packedStencil 1 132).rules)
      (ws := Seven.GateG1.W236) (bad := Seven.GateG1.B236) (packedStencil 1 132).tagged
      (RefereeRows.table (P:=(packedStencil 1 132)) (M:=Seven.GateG1.P236) (words:=Seven.GateG1.W236) (bad:=Seven.GateG1.B236)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T236)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_137 : Covers (packedStencil 1 137).kinds (packedStencil 1 137).rules alpha1betaModes.m137.bad := by
  have tmp : Covers (packedStencil 1 137).kinds (packedStencil 1 137).rules Seven.GateG1.B220 :=
    cover_of_table (ks := (packedStencil 1 137).kinds) (rs := (packedStencil 1 137).rules)
      (ws := Seven.GateG1.W220) (bad := Seven.GateG1.B220) (packedStencil 1 137).tagged
      (RefereeRows.table (P:=(packedStencil 1 137)) (M:=Seven.GateG1.P220) (words:=Seven.GateG1.W220) (bad:=Seven.GateG1.B220)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T220)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_139 : Covers (packedStencil 1 139).kinds (packedStencil 1 139).rules alpha1betaModes.m139.bad := by
  have tmp : Covers (packedStencil 1 139).kinds (packedStencil 1 139).rules Seven.GateG1.B176 :=
    cover_of_table (ks := (packedStencil 1 139).kinds) (rs := (packedStencil 1 139).rules)
      (ws := Seven.GateG1.W176) (bad := Seven.GateG1.B176) (packedStencil 1 139).tagged
      (RefereeRows.table (P:=(packedStencil 1 139)) (M:=Seven.GateG1.P176) (words:=Seven.GateG1.W176) (bad:=Seven.GateG1.B176)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T176)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_140 : Covers (packedStencil 1 140).kinds (packedStencil 1 140).rules alpha1betaModes.m140.bad := by
  have tmp : Covers (packedStencil 1 140).kinds (packedStencil 1 140).rules Seven.GateG1.B222 :=
    cover_of_table (ks := (packedStencil 1 140).kinds) (rs := (packedStencil 1 140).rules)
      (ws := Seven.GateG1.W222) (bad := Seven.GateG1.B222) (packedStencil 1 140).tagged
      (RefereeRows.table (P:=(packedStencil 1 140)) (M:=Seven.GateG1.P222) (words:=Seven.GateG1.W222) (bad:=Seven.GateG1.B222)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T222)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_142 : Covers (packedStencil 1 142).kinds (packedStencil 1 142).rules alpha1betaModes.m142.bad := by
  have tmp : Covers (packedStencil 1 142).kinds (packedStencil 1 142).rules Seven.GateG1.B239 :=
    cover_of_table (ks := (packedStencil 1 142).kinds) (rs := (packedStencil 1 142).rules)
      (ws := Seven.GateG1.W239) (bad := Seven.GateG1.B239) (packedStencil 1 142).tagged
      (RefereeRows.table (P:=(packedStencil 1 142)) (M:=Seven.GateG1.P239) (words:=Seven.GateG1.W239) (bad:=Seven.GateG1.B239)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T239)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_143 : Covers (packedStencil 1 143).kinds (packedStencil 1 143).rules alpha1betaModes.m143.bad := by
  have tmp : Covers (packedStencil 1 143).kinds (packedStencil 1 143).rules Seven.GateG1.B263 :=
    cover_of_table (ks := (packedStencil 1 143).kinds) (rs := (packedStencil 1 143).rules)
      (ws := Seven.GateG1.W263) (bad := Seven.GateG1.B263) (packedStencil 1 143).tagged
      (RefereeRows.table (P:=(packedStencil 1 143)) (M:=Seven.GateG1.P263) (words:=Seven.GateG1.W263) (bad:=Seven.GateG1.B263)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T263)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_145 : Covers (packedStencil 1 145).kinds (packedStencil 1 145).rules alpha1betaModes.m145.bad := by
  have tmp : Covers (packedStencil 1 145).kinds (packedStencil 1 145).rules Seven.GateG1.B177 :=
    cover_of_table (ks := (packedStencil 1 145).kinds) (rs := (packedStencil 1 145).rules)
      (ws := Seven.GateG1.W177) (bad := Seven.GateG1.B177) (packedStencil 1 145).tagged
      (RefereeRows.table (P:=(packedStencil 1 145)) (M:=Seven.GateG1.P177) (words:=Seven.GateG1.W177) (bad:=Seven.GateG1.B177)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T177)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
