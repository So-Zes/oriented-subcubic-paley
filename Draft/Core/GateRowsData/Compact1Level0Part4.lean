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

theorem cover1_191 : Covers (packedStencil 1 191).kinds (packedStencil 1 191).rules alpha1betaModes.m191.bad := by
  have tmp : Covers (packedStencil 1 191).kinds (packedStencil 1 191).rules Seven.GateG1.B227 :=
    cover_of_table (ks := (packedStencil 1 191).kinds) (rs := (packedStencil 1 191).rules)
      (ws := Seven.GateG1.W227) (bad := Seven.GateG1.B227) (packedStencil 1 191).tagged
      (RefereeRows.table (P:=(packedStencil 1 191)) (M:=Seven.GateG1.P227) (words:=Seven.GateG1.W227) (bad:=Seven.GateG1.B227)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T227)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_193 : Covers (packedStencil 1 193).kinds (packedStencil 1 193).rules alpha1betaModes.m193.bad := by
  have tmp : Covers (packedStencil 1 193).kinds (packedStencil 1 193).rules Seven.GateG1.B191 :=
    cover_of_table (ks := (packedStencil 1 193).kinds) (rs := (packedStencil 1 193).rules)
      (ws := Seven.GateG1.W191) (bad := Seven.GateG1.B191) (packedStencil 1 193).tagged
      (RefereeRows.table (P:=(packedStencil 1 193)) (M:=Seven.GateG1.P191) (words:=Seven.GateG1.W191) (bad:=Seven.GateG1.B191)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T191)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_199 : Covers (packedStencil 1 199).kinds (packedStencil 1 199).rules alpha1betaModes.m199.bad := by
  have tmp : Covers (packedStencil 1 199).kinds (packedStencil 1 199).rules Seven.GateG1.B194 :=
    cover_of_table (ks := (packedStencil 1 199).kinds) (rs := (packedStencil 1 199).rules)
      (ws := Seven.GateG1.W194) (bad := Seven.GateG1.B194) (packedStencil 1 199).tagged
      (RefereeRows.table (P:=(packedStencil 1 199)) (M:=Seven.GateG1.P194) (words:=Seven.GateG1.W194) (bad:=Seven.GateG1.B194)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T194)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_201 : Covers (packedStencil 1 201).kinds (packedStencil 1 201).rules alpha1betaModes.m201.bad := by
  have tmp : Covers (packedStencil 1 201).kinds (packedStencil 1 201).rules Seven.GateG1.B199 :=
    cover_of_table (ks := (packedStencil 1 201).kinds) (rs := (packedStencil 1 201).rules)
      (ws := Seven.GateG1.W199) (bad := Seven.GateG1.B199) (packedStencil 1 201).tagged
      (RefereeRows.table (P:=(packedStencil 1 201)) (M:=Seven.GateG1.P199) (words:=Seven.GateG1.W199) (bad:=Seven.GateG1.B199)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T199)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 2 3 0x24).toArray) (by decide +kernel) w hw

theorem cover1_217 : Covers (packedStencil 1 217).kinds (packedStencil 1 217).rules alpha1betaModes.m217.bad := by
  have tmp : Covers (packedStencil 1 217).kinds (packedStencil 1 217).rules Seven.GateG1.B255 :=
    cover_of_table (ks := (packedStencil 1 217).kinds) (rs := (packedStencil 1 217).rules)
      (ws := Seven.GateG1.W255) (bad := Seven.GateG1.B255) (packedStencil 1 217).tagged
      (RefereeRows.table (P:=(packedStencil 1 217)) (M:=Seven.GateG1.P255) (words:=Seven.GateG1.W255) (bad:=Seven.GateG1.B255)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T255)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_218 : Covers (packedStencil 1 218).kinds (packedStencil 1 218).rules alpha1betaModes.m218.bad := by
  have tmp : Covers (packedStencil 1 218).kinds (packedStencil 1 218).rules Seven.GateG1.B269 :=
    cover_of_table (ks := (packedStencil 1 218).kinds) (rs := (packedStencil 1 218).rules)
      (ws := Seven.GateG1.W269) (bad := Seven.GateG1.B269) (packedStencil 1 218).tagged
      (RefereeRows.table (P:=(packedStencil 1 218)) (M:=Seven.GateG1.P269) (words:=Seven.GateG1.W269) (bad:=Seven.GateG1.B269)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T269)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_222 : Covers (packedStencil 1 222).kinds (packedStencil 1 222).rules alpha1betaModes.m222.bad := by
  have tmp : Covers (packedStencil 1 222).kinds (packedStencil 1 222).rules Seven.GateG1.B279 :=
    cover_of_table (ks := (packedStencil 1 222).kinds) (rs := (packedStencil 1 222).rules)
      (ws := Seven.GateG1.W279) (bad := Seven.GateG1.B279) (packedStencil 1 222).tagged
      (RefereeRows.table (P:=(packedStencil 1 222)) (M:=Seven.GateG1.P279) (words:=Seven.GateG1.W279) (bad:=Seven.GateG1.B279)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T279)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
