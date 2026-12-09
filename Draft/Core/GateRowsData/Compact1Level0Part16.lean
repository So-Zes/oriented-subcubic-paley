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
public import Draft.Parts.Tables.GateG1_06
public import Draft.Parts.Tables.GateG1_07

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover1_839 : Covers (packedStencil 1 839).kinds (packedStencil 1 839).rules alpha1betaModes.m839.bad := by
  have tmp : Covers (packedStencil 1 839).kinds (packedStencil 1 839).rules Seven.GateG1.B137 :=
    cover_of_table (ks := (packedStencil 1 839).kinds) (rs := (packedStencil 1 839).rules)
      (ws := Seven.GateG1.W137) (bad := Seven.GateG1.B137) (packedStencil 1 839).tagged
      (RefereeRows.table (P:=(packedStencil 1 839)) (M:=Seven.GateG1.P137) (words:=Seven.GateG1.W137) (bad:=Seven.GateG1.B137)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T137)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 0 1 0x0).toArray) (by decide +kernel) w hw

theorem cover1_841 : Covers (packedStencil 1 841).kinds (packedStencil 1 841).rules alpha1betaModes.m841.bad := by
  have tmp : Covers (packedStencil 1 841).kinds (packedStencil 1 841).rules Seven.GateG1.B129 :=
    cover_of_table (ks := (packedStencil 1 841).kinds) (rs := (packedStencil 1 841).rules)
      (ws := Seven.GateG1.W129) (bad := Seven.GateG1.B129) (packedStencil 1 841).tagged
      (RefereeRows.table (P:=(packedStencil 1 841)) (M:=Seven.GateG1.P129) (words:=Seven.GateG1.W129) (bad:=Seven.GateG1.B129)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T129)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_842 : Covers (packedStencil 1 842).kinds (packedStencil 1 842).rules alpha1betaModes.m842.bad := by
  have tmp : Covers (packedStencil 1 842).kinds (packedStencil 1 842).rules Seven.GateG1.B143 :=
    cover_of_table (ks := (packedStencil 1 842).kinds) (rs := (packedStencil 1 842).rules)
      (ws := Seven.GateG1.W143) (bad := Seven.GateG1.B143) (packedStencil 1 842).tagged
      (RefereeRows.table (P:=(packedStencil 1 842)) (M:=Seven.GateG1.P143) (words:=Seven.GateG1.W143) (bad:=Seven.GateG1.B143)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T143)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 2 3 0x24).toArray) (by decide +kernel) w hw

theorem cover1_844 : Covers (packedStencil 1 844).kinds (packedStencil 1 844).rules alpha1betaModes.m844.bad := by
  have tmp : Covers (packedStencil 1 844).kinds (packedStencil 1 844).rules Seven.GateG1.B157 :=
    cover_of_table (ks := (packedStencil 1 844).kinds) (rs := (packedStencil 1 844).rules)
      (ws := Seven.GateG1.W157) (bad := Seven.GateG1.B157) (packedStencil 1 844).tagged
      (RefereeRows.table (P:=(packedStencil 1 844)) (M:=Seven.GateG1.P157) (words:=Seven.GateG1.W157) (bad:=Seven.GateG1.B157)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T157)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 0 1 0x0).toArray) (by decide +kernel) w hw

theorem cover1_847 : Covers (packedStencil 1 847).kinds (packedStencil 1 847).rules alpha1betaModes.m847.bad := by
  have tmp : Covers (packedStencil 1 847).kinds (packedStencil 1 847).rules Seven.GateG1.B131 :=
    cover_of_table (ks := (packedStencil 1 847).kinds) (rs := (packedStencil 1 847).rules)
      (ws := Seven.GateG1.W131) (bad := Seven.GateG1.B131) (packedStencil 1 847).tagged
      (RefereeRows.table (P:=(packedStencil 1 847)) (M:=Seven.GateG1.P131) (words:=Seven.GateG1.W131) (bad:=Seven.GateG1.B131)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T131)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_848 : Covers (packedStencil 1 848).kinds (packedStencil 1 848).rules alpha1betaModes.m848.bad := by
  have tmp : Covers (packedStencil 1 848).kinds (packedStencil 1 848).rules Seven.GateG1.B146 :=
    cover_of_table (ks := (packedStencil 1 848).kinds) (rs := (packedStencil 1 848).rules)
      (ws := Seven.GateG1.W146) (bad := Seven.GateG1.B146) (packedStencil 1 848).tagged
      (RefereeRows.table (P:=(packedStencil 1 848)) (M:=Seven.GateG1.P146) (words:=Seven.GateG1.W146) (bad:=Seven.GateG1.B146)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T146)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 3 6 0x2c688).toArray) (by decide +kernel) w hw

theorem cover1_849 : Covers (packedStencil 1 849).kinds (packedStencil 1 849).rules alpha1betaModes.m849.bad := by
  have tmp : Covers (packedStencil 1 849).kinds (packedStencil 1 849).rules Seven.GateG1.B133 :=
    cover_of_table (ks := (packedStencil 1 849).kinds) (rs := (packedStencil 1 849).rules)
      (ws := Seven.GateG1.W133) (bad := Seven.GateG1.B133) (packedStencil 1 849).tagged
      (RefereeRows.table (P:=(packedStencil 1 849)) (M:=Seven.GateG1.P133) (words:=Seven.GateG1.W133) (bad:=Seven.GateG1.B133)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T133)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 2 4 0xe4).toArray) (by decide +kernel) w hw

theorem cover1_852 : Covers (packedStencil 1 852).kinds (packedStencil 1 852).rules alpha1betaModes.m852.bad := by
  have tmp : Covers (packedStencil 1 852).kinds (packedStencil 1 852).rules Seven.GateG1.B160 :=
    cover_of_table (ks := (packedStencil 1 852).kinds) (rs := (packedStencil 1 852).rules)
      (ws := Seven.GateG1.W160) (bad := Seven.GateG1.B160) (packedStencil 1 852).tagged
      (RefereeRows.table (P:=(packedStencil 1 852)) (M:=Seven.GateG1.P160) (words:=Seven.GateG1.W160) (bad:=Seven.GateG1.B160)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T160)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 2 3 0x24).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
