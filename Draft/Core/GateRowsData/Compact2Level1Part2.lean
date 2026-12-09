module

public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.Compact0Level0Part0
public import Draft.Core.GateRowsData.Compact0Level0Part1
public import Draft.Core.GateRowsData.Compact0Level0Part2
public import Draft.Core.GateRowsData.Compact0Level0Part3
public import Draft.Core.GateRowsData.Compact0Level0Part4
public import Draft.Core.GateRowsData.gamma0betaModes
public import Draft.Core.GateSuppressedTable

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover2_178 : Covers (packedStencil 2 178).kinds (packedStencil 2 178).rules gamma0betaModes.m178.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[3,1,0,4,2],[2,1,4,0,3]⟩⟩
  apply a.covers (src:=(packedStencil 0 293).rules) (ks:=(packedStencil 0 293).kinds) (by decide +kernel) cover0_293
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 293).kinds (packedStencil 2 178).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_184 : Covers (packedStencil 2 184).kinds (packedStencil 2 184).rules gamma0betaModes.m184.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[3,1,0,4,2],[2,1,4,0,3]⟩⟩
  apply a.covers (src:=(packedStencil 0 535).rules) (ks:=(packedStencil 0 535).kinds) (by decide +kernel) cover0_535
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 535).kinds (packedStencil 2 184).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_194 : Covers (packedStencil 2 194).kinds (packedStencil 2 194).rules gamma0betaModes.m194.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[3,1,0,4,2],[2,1,4,0,3]⟩⟩
  apply a.covers (src:=(packedStencil 0 133).rules) (ks:=(packedStencil 0 133).kinds) (by decide +kernel) cover0_133
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 133).kinds (packedStencil 2 194).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_196 : Covers (packedStencil 2 196).kinds (packedStencil 2 196).rules gamma0betaModes.m196.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[3,1,0,4,2],[2,1,4,0,3]⟩⟩
  apply a.covers (src:=(packedStencil 0 131).rules) (ks:=(packedStencil 0 131).kinds) (by decide +kernel) cover0_131
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 131).kinds (packedStencil 2 196).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_200 : Covers (packedStencil 2 200).kinds (packedStencil 2 200).rules gamma0betaModes.m200.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[2,0,4,3,1],[1,4,0,3,2]⟩⟩
  apply a.covers (src:=(packedStencil 0 375).rules) (ks:=(packedStencil 0 375).kinds) (by decide +kernel) cover0_375
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 375).kinds (packedStencil 2 200).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_202 : Covers (packedStencil 2 202).kinds (packedStencil 2 202).rules gamma0betaModes.m202.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[3,1,0,5,4,2],[2,1,5,0,4,3]⟩⟩
  apply a.covers (src:=(packedStencil 0 373).rules) (ks:=(packedStencil 0 373).kinds) (by decide +kernel) cover0_373
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 373).kinds (packedStencil 2 202).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_204 : Covers (packedStencil 2 204).kinds (packedStencil 2 204).rules gamma0betaModes.m204.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[2,0,4,3,1],[1,4,0,3,2]⟩⟩
  apply a.covers (src:=(packedStencil 0 371).rules) (ks:=(packedStencil 0 371).kinds) (by decide +kernel) cover0_371
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 371).kinds (packedStencil 2 204).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_208 : Covers (packedStencil 2 208).kinds (packedStencil 2 208).rules gamma0betaModes.m208.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[2,0,4,3,1],[1,4,0,3,2]⟩⟩
  apply a.covers (src:=(packedStencil 0 615).rules) (ks:=(packedStencil 0 615).kinds) (by decide +kernel) cover0_615
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 615).kinds (packedStencil 2 208).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_210 : Covers (packedStencil 2 210).kinds (packedStencil 2 210).rules gamma0betaModes.m210.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[2,0,4,3,1],[1,4,0,3,2]⟩⟩
  apply a.covers (src:=(packedStencil 0 613).rules) (ks:=(packedStencil 0 613).kinds) (by decide +kernel) cover0_613
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 613).kinds (packedStencil 2 210).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_220 : Covers (packedStencil 2 220).kinds (packedStencil 2 220).rules gamma0betaModes.m220.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[3,1,0,4,2],[2,1,4,0,3]⟩⟩
  apply a.covers (src:=(packedStencil 0 211).rules) (ks:=(packedStencil 0 211).kinds) (by decide +kernel) cover0_211
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 211).kinds (packedStencil 2 220).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_226 : Covers (packedStencil 2 226).kinds (packedStencil 2 226).rules gamma0betaModes.m226.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[2,0,4,3,1],[1,4,0,3,2]⟩⟩
  apply a.covers (src:=(packedStencil 0 453).rules) (ks:=(packedStencil 0 453).kinds) (by decide +kernel) cover0_453
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 453).kinds (packedStencil 2 226).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_228 : Covers (packedStencil 2 228).kinds (packedStencil 2 228).rules gamma0betaModes.m228.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[2,0,4,3,1],[1,4,0,3,2]⟩⟩
  apply a.covers (src:=(packedStencil 0 451).rules) (ks:=(packedStencil 0 451).kinds) (by decide +kernel) cover0_451
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 451).kinds (packedStencil 2 228).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
