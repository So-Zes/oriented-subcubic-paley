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
public import Draft.Parts.Tables.GateG1_09
public import Draft.Parts.Tables.GateG1_10

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover1_1563 : Covers (packedStencil 1 1563).kinds (packedStencil 1 1563).rules alpha1betaModes.m1563.bad := by
  have tmp : Covers (packedStencil 1 1563).kinds (packedStencil 1 1563).rules Seven.GateG1.B278 :=
    cover_of_table (ks := (packedStencil 1 1563).kinds) (rs := (packedStencil 1 1563).rules)
      (ws := Seven.GateG1.W278) (bad := Seven.GateG1.B278) (packedStencil 1 1563).tagged
      (RefereeRows.table (P:=(packedStencil 1 1563)) (M:=Seven.GateG1.P278) (words:=Seven.GateG1.W278) (bad:=Seven.GateG1.B278)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T278)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 2 3 0x24).toArray) (by decide +kernel) w hw

theorem cover1_1568 : Covers (packedStencil 1 1568).kinds (packedStencil 1 1568).rules alpha1betaModes.m1568.bad := by
  have tmp : Covers (packedStencil 1 1568).kinds (packedStencil 1 1568).rules Seven.GateG1.B231 :=
    cover_of_table (ks := (packedStencil 1 1568).kinds) (rs := (packedStencil 1 1568).rules)
      (ws := Seven.GateG1.W231) (bad := Seven.GateG1.B231) (packedStencil 1 1568).tagged
      (RefereeRows.table (P:=(packedStencil 1 1568)) (M:=Seven.GateG1.P231) (words:=Seven.GateG1.W231) (bad:=Seven.GateG1.B231)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T231)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 4 12 0xba9876543210).toArray) (by decide +kernel) w hw

theorem cover1_1570 : Covers (packedStencil 1 1570).kinds (packedStencil 1 1570).rules alpha1betaModes.m1570.bad := by
  have tmp : Covers (packedStencil 1 1570).kinds (packedStencil 1 1570).rules Seven.GateG1.B211 :=
    cover_of_table (ks := (packedStencil 1 1570).kinds) (rs := (packedStencil 1 1570).rules)
      (ws := Seven.GateG1.W211) (bad := Seven.GateG1.B211) (packedStencil 1 1570).tagged
      (RefereeRows.table (P:=(packedStencil 1 1570)) (M:=Seven.GateG1.P211) (words:=Seven.GateG1.W211) (bad:=Seven.GateG1.B211)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T211)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 2 3 0x24).toArray) (by decide +kernel) w hw

theorem cover1_1576 : Covers (packedStencil 1 1576).kinds (packedStencil 1 1576).rules alpha1betaModes.m1576.bad := by
  have tmp : Covers (packedStencil 1 1576).kinds (packedStencil 1 1576).rules Seven.GateG1.B212 :=
    cover_of_table (ks := (packedStencil 1 1576).kinds) (rs := (packedStencil 1 1576).rules)
      (ws := Seven.GateG1.W212) (bad := Seven.GateG1.B212) (packedStencil 1 1576).tagged
      (RefereeRows.table (P:=(packedStencil 1 1576)) (M:=Seven.GateG1.P212) (words:=Seven.GateG1.W212) (bad:=Seven.GateG1.B212)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T212)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 5 30 0x3bcdeb38bdab49ca307b9ac5a928398a418820).toArray) (by decide +kernel) w hw

theorem cover1_1578 : Covers (packedStencil 1 1578).kinds (packedStencil 1 1578).rules alpha1betaModes.m1578.bad := by
  have tmp : Covers (packedStencil 1 1578).kinds (packedStencil 1 1578).rules Seven.GateG1.B213 :=
    cover_of_table (ks := (packedStencil 1 1578).kinds) (rs := (packedStencil 1 1578).rules)
      (ws := Seven.GateG1.W213) (bad := Seven.GateG1.B213) (packedStencil 1 1578).tagged
      (RefereeRows.table (P:=(packedStencil 1 1578)) (M:=Seven.GateG1.P213) (words:=Seven.GateG1.W213) (bad:=Seven.GateG1.B213)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T213)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 5 18 0x2307b9ac5a928398a418820).toArray) (by decide +kernel) w hw

theorem cover1_1584 : Covers (packedStencil 1 1584).kinds (packedStencil 1 1584).rules alpha1betaModes.m1584.bad := by
  have tmp : Covers (packedStencil 1 1584).kinds (packedStencil 1 1584).rules Seven.GateG1.B254 :=
    cover_of_table (ks := (packedStencil 1 1584).kinds) (rs := (packedStencil 1 1584).rules)
      (ws := Seven.GateG1.W254) (bad := Seven.GateG1.B254) (packedStencil 1 1584).tagged
      (RefereeRows.table (P:=(packedStencil 1 1584)) (M:=Seven.GateG1.P254) (words:=Seven.GateG1.W254) (bad:=Seven.GateG1.B254)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T254)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 3 6 0x2c688).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
