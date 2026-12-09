module

public import Draft.Core.GateMirrorBank
public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateSuppressedTable
public import Draft.Parts.Tables.GateG1_08

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover1_1098 : Covers (packedStencil 1 1098).kinds (packedStencil 1 1098).rules alpha1betaModes.m1098.bad := by
  have tmp : Covers (packedStencil 1 1098).kinds (packedStencil 1 1098).rules Seven.GateG1.B175 :=
    cover_of_table (ks := (packedStencil 1 1098).kinds) (rs := (packedStencil 1 1098).rules)
      (ws := Seven.GateG1.W175) (bad := Seven.GateG1.B175) (packedStencil 1 1098).tagged
      (RefereeRows.table (P:=(packedStencil 1 1098)) (M:=Seven.GateG1.P175) (words:=Seven.GateG1.W175) (bad:=Seven.GateG1.B175)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T175)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 8 60 0x3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100 ++
      wordBlock 8 60 0x77767574737271706f6e6d6c6b6a696867666564636261605f5e5d5c5b5a595857565554535251504f4e4d4c4b4a494847464544434241403f3e3d3c ++
      wordBlock 8 27 0x9291908f8e8d8c8b8a898887868584838281807f7e7d7c7b7a7978).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
