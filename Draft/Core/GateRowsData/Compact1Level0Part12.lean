module

public import Draft.Core.GateMirrorBank
public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart2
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

theorem cover1_604 : Covers (packedStencil 1 604).kinds (packedStencil 1 604).rules alpha1betaModes.m604.bad := by
  have tmp : Covers (packedStencil 1 604).kinds (packedStencil 1 604).rules Seven.GateG1.B208 :=
    cover_of_table (ks := (packedStencil 1 604).kinds) (rs := (packedStencil 1 604).rules)
      (ws := Seven.GateG1.W208) (bad := Seven.GateG1.B208) (packedStencil 1 604).tagged
      (RefereeRows.table (P:=(packedStencil 1 604)) (M:=Seven.GateG1.P208) (words:=Seven.GateG1.W208) (bad:=Seven.GateG1.B208)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T208)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 7 60 0x76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 ++
      wordBlock 7 7 0x10a0c07ef9ebc).toArray) (by decide +kernel) w hw

theorem cover1_606 : Covers (packedStencil 1 606).kinds (packedStencil 1 606).rules alpha1betaModes.m606.bad := by
  have tmp : Covers (packedStencil 1 606).kinds (packedStencil 1 606).rules Seven.GateG1.B209 :=
    cover_of_table (ks := (packedStencil 1 606).kinds) (rs := (packedStencil 1 606).rules)
      (ws := Seven.GateG1.W209) (bad := Seven.GateG1.B209) (packedStencil 1 606).tagged
      (RefereeRows.table (P:=(packedStencil 1 606)) (M:=Seven.GateG1.P209) (words:=Seven.GateG1.W209) (bad:=Seven.GateG1.B209)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T209)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 5 30 0x3bcdeb38bdab49ca307b9ac5a928398a418820).toArray) (by decide +kernel) w hw

theorem cover1_612 : Covers (packedStencil 1 612).kinds (packedStencil 1 612).rules alpha1betaModes.m612.bad := by
  have tmp : Covers (packedStencil 1 612).kinds (packedStencil 1 612).rules Seven.GateG1.B252 :=
    cover_of_table (ks := (packedStencil 1 612).kinds) (rs := (packedStencil 1 612).rules)
      (ws := Seven.GateG1.W252) (bad := Seven.GateG1.B252) (packedStencil 1 612).tagged
      (RefereeRows.table (P:=(packedStencil 1 612)) (M:=Seven.GateG1.P252) (words:=Seven.GateG1.W252) (bad:=Seven.GateG1.B252)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T252)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 3 6 0x2c688).toArray) (by decide +kernel) w hw

theorem cover1_622 : Covers (packedStencil 1 622).kinds (packedStencil 1 622).rules alpha1betaModes.m622.bad := by
  have tmp : Covers (packedStencil 1 622).kinds (packedStencil 1 622).rules Seven.GateG1.B256 :=
    cover_of_table (ks := (packedStencil 1 622).kinds) (rs := (packedStencil 1 622).rules)
      (ws := Seven.GateG1.W256) (bad := Seven.GateG1.B256) (packedStencil 1 622).tagged
      (RefereeRows.table (P:=(packedStencil 1 622)) (M:=Seven.GateG1.P256) (words:=Seven.GateG1.W256) (bad:=Seven.GateG1.B256)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T256)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_623 : Covers (packedStencil 1 623).kinds (packedStencil 1 623).rules alpha1betaModes.m623.bad := by
  have tmp : Covers (packedStencil 1 623).kinds (packedStencil 1 623).rules Seven.GateG1.B270 :=
    cover_of_table (ks := (packedStencil 1 623).kinds) (rs := (packedStencil 1 623).rules)
      (ws := Seven.GateG1.W270) (bad := Seven.GateG1.B270) (packedStencil 1 623).tagged
      (RefereeRows.table (P:=(packedStencil 1 623)) (M:=Seven.GateG1.P270) (words:=Seven.GateG1.W270) (bad:=Seven.GateG1.B270)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T270)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 4 9 0x876543210).toArray) (by decide +kernel) w hw

theorem cover1_630 : Covers (packedStencil 1 630).kinds (packedStencil 1 630).rules alpha1betaModes.m630.bad := by
  have tmp : Covers (packedStencil 1 630).kinds (packedStencil 1 630).rules Seven.GateG1.B257 :=
    cover_of_table (ks := (packedStencil 1 630).kinds) (rs := (packedStencil 1 630).rules)
      (ws := Seven.GateG1.W257) (bad := Seven.GateG1.B257) (packedStencil 1 630).tagged
      (RefereeRows.table (P:=(packedStencil 1 630)) (M:=Seven.GateG1.P257) (words:=Seven.GateG1.W257) (bad:=Seven.GateG1.B257)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T257)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 4 9 0x876543210).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
