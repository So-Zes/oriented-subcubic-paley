module

public import Draft.Core.GateMirrorBank
public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateSuppressedTable
public import Draft.Parts.Tables.GateG1_06
public import Draft.Parts.Tables.GateG1_07
public import Draft.Parts.Tables.GateG1_09
public import Draft.Parts.Tables.GateG1_10

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover1_97 : Covers (packedStencil 1 97).kinds (packedStencil 1 97).rules alpha1betaModes.m97.bad := by
  have tmp : Covers (packedStencil 1 97).kinds (packedStencil 1 97).rules Seven.GateG1.B148 :=
    cover_of_table (ks := (packedStencil 1 97).kinds) (rs := (packedStencil 1 97).rules)
      (ws := Seven.GateG1.W148) (bad := Seven.GateG1.B148) (packedStencil 1 97).tagged
      (RefereeRows.table (P:=(packedStencil 1 97)) (M:=Seven.GateG1.P148) (words:=Seven.GateG1.W148) (bad:=Seven.GateG1.B148)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T148)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_98 : Covers (packedStencil 1 98).kinds (packedStencil 1 98).rules alpha1betaModes.m98.bad := by
  have tmp : Covers (packedStencil 1 98).kinds (packedStencil 1 98).rules Seven.GateG1.B214 :=
    cover_of_table (ks := (packedStencil 1 98).kinds) (rs := (packedStencil 1 98).rules)
      (ws := Seven.GateG1.W214) (bad := Seven.GateG1.B214) (packedStencil 1 98).tagged
      (RefereeRows.table (P:=(packedStencil 1 98)) (M:=Seven.GateG1.P214) (words:=Seven.GateG1.W214) (bad:=Seven.GateG1.B214)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T214)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_103 : Covers (packedStencil 1 103).kinds (packedStencil 1 103).rules alpha1betaModes.m103.bad := by
  have tmp : Covers (packedStencil 1 103).kinds (packedStencil 1 103).rules Seven.GateG1.B162 :=
    cover_of_table (ks := (packedStencil 1 103).kinds) (rs := (packedStencil 1 103).rules)
      (ws := Seven.GateG1.W162) (bad := Seven.GateG1.B162) (packedStencil 1 103).tagged
      (RefereeRows.table (P:=(packedStencil 1 103)) (M:=Seven.GateG1.P162) (words:=Seven.GateG1.W162) (bad:=Seven.GateG1.B162)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T162)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_104 : Covers (packedStencil 1 104).kinds (packedStencil 1 104).rules alpha1betaModes.m104.bad := by
  have tmp : Covers (packedStencil 1 104).kinds (packedStencil 1 104).rules Seven.GateG1.B218 :=
    cover_of_table (ks := (packedStencil 1 104).kinds) (rs := (packedStencil 1 104).rules)
      (ws := Seven.GateG1.W218) (bad := Seven.GateG1.B218) (packedStencil 1 104).tagged
      (RefereeRows.table (P:=(packedStencil 1 104)) (M:=Seven.GateG1.P218) (words:=Seven.GateG1.W218) (bad:=Seven.GateG1.B218)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T218)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_105 : Covers (packedStencil 1 105).kinds (packedStencil 1 105).rules alpha1betaModes.m105.bad := by
  have tmp : Covers (packedStencil 1 105).kinds (packedStencil 1 105).rules Seven.GateG1.B232 :=
    cover_of_table (ks := (packedStencil 1 105).kinds) (rs := (packedStencil 1 105).rules)
      (ws := Seven.GateG1.W232) (bad := Seven.GateG1.B232) (packedStencil 1 105).tagged
      (RefereeRows.table (P:=(packedStencil 1 105)) (M:=Seven.GateG1.P232) (words:=Seven.GateG1.W232) (bad:=Seven.GateG1.B232)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T232)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_106 : Covers (packedStencil 1 106).kinds (packedStencil 1 106).rules alpha1betaModes.m106.bad := by
  have tmp : Covers (packedStencil 1 106).kinds (packedStencil 1 106).rules Seven.GateG1.B234 :=
    cover_of_table (ks := (packedStencil 1 106).kinds) (rs := (packedStencil 1 106).rules)
      (ws := Seven.GateG1.W234) (bad := Seven.GateG1.B234) (packedStencil 1 106).tagged
      (RefereeRows.table (P:=(packedStencil 1 106)) (M:=Seven.GateG1.P234) (words:=Seven.GateG1.W234) (bad:=Seven.GateG1.B234)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T234)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_107 : Covers (packedStencil 1 107).kinds (packedStencil 1 107).rules alpha1betaModes.m107.bad := by
  have tmp : Covers (packedStencil 1 107).kinds (packedStencil 1 107).rules Seven.GateG1.B261 :=
    cover_of_table (ks := (packedStencil 1 107).kinds) (rs := (packedStencil 1 107).rules)
      (ws := Seven.GateG1.W261) (bad := Seven.GateG1.B261) (packedStencil 1 107).tagged
      (RefereeRows.table (P:=(packedStencil 1 107)) (M:=Seven.GateG1.P261) (words:=Seven.GateG1.W261) (bad:=Seven.GateG1.B261)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T261)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_113 : Covers (packedStencil 1 113).kinds (packedStencil 1 113).rules alpha1betaModes.m113.bad := by
  have tmp : Covers (packedStencil 1 113).kinds (packedStencil 1 113).rules Seven.GateG1.B134 :=
    cover_of_table (ks := (packedStencil 1 113).kinds) (rs := (packedStencil 1 113).rules)
      (ws := Seven.GateG1.W134) (bad := Seven.GateG1.B134) (packedStencil 1 113).tagged
      (RefereeRows.table (P:=(packedStencil 1 113)) (M:=Seven.GateG1.P134) (words:=Seven.GateG1.W134) (bad:=Seven.GateG1.B134)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T134)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_116 : Covers (packedStencil 1 116).kinds (packedStencil 1 116).rules alpha1betaModes.m116.bad := by
  have tmp : Covers (packedStencil 1 116).kinds (packedStencil 1 116).rules Seven.GateG1.B215 :=
    cover_of_table (ks := (packedStencil 1 116).kinds) (rs := (packedStencil 1 116).rules)
      (ws := Seven.GateG1.W215) (bad := Seven.GateG1.B215) (packedStencil 1 116).tagged
      (RefereeRows.table (P:=(packedStencil 1 116)) (M:=Seven.GateG1.P215) (words:=Seven.GateG1.W215) (bad:=Seven.GateG1.B215)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T215)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_119 : Covers (packedStencil 1 119).kinds (packedStencil 1 119).rules alpha1betaModes.m119.bad := by
  have tmp : Covers (packedStencil 1 119).kinds (packedStencil 1 119).rules Seven.GateG1.B135 :=
    cover_of_table (ks := (packedStencil 1 119).kinds) (rs := (packedStencil 1 119).rules)
      (ws := Seven.GateG1.W135) (bad := Seven.GateG1.B135) (packedStencil 1 119).tagged
      (RefereeRows.table (P:=(packedStencil 1 119)) (M:=Seven.GateG1.P135) (words:=Seven.GateG1.W135) (bad:=Seven.GateG1.B135)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T135)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_121 : Covers (packedStencil 1 121).kinds (packedStencil 1 121).rules alpha1betaModes.m121.bad := by
  have tmp : Covers (packedStencil 1 121).kinds (packedStencil 1 121).rules Seven.GateG1.B125 :=
    cover_of_table (ks := (packedStencil 1 121).kinds) (rs := (packedStencil 1 121).rules)
      (ws := Seven.GateG1.W125) (bad := Seven.GateG1.B125) (packedStencil 1 121).tagged
      (RefereeRows.table (P:=(packedStencil 1 121)) (M:=Seven.GateG1.P125) (words:=Seven.GateG1.W125) (bad:=Seven.GateG1.B125)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T125)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover1_122 : Covers (packedStencil 1 122).kinds (packedStencil 1 122).rules alpha1betaModes.m122.bad := by
  have tmp : Covers (packedStencil 1 122).kinds (packedStencil 1 122).rules Seven.GateG1.B139 :=
    cover_of_table (ks := (packedStencil 1 122).kinds) (rs := (packedStencil 1 122).rules)
      (ws := Seven.GateG1.W139) (bad := Seven.GateG1.B139) (packedStencil 1 122).tagged
      (RefereeRows.table (P:=(packedStencil 1 122)) (M:=Seven.GateG1.P139) (words:=Seven.GateG1.W139) (bad:=Seven.GateG1.B139)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T139)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
