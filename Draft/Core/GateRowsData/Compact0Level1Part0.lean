module

public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.Compact0Level0Part0
public import Draft.Core.GateRowsData.Compact0Level0Part2
public import Draft.Core.GateRowsData.K4Modes
public import Draft.Core.GateSuppressedTable

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover0_393 : Covers (packedStencil 0 393).kinds (packedStencil 0 393).rules K4Modes.m393.bad := by
  let n : GateRenaming := ⟨[3,2,1,0],[4,2,3,1,0],[4,3,1,2,0]⟩
  have first := cover0_229.turned (by decide +kernel) (packedStencil 0 229).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 0 229).kinds (packedStencil 0 393).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_399 : Covers (packedStencil 0 399).kinds (packedStencil 0 399).rules K4Modes.m399.bad := by
  let n : GateRenaming := ⟨[3,2,1,0],[4,2,3,1,0],[4,3,1,2,0]⟩
  have first := cover0_157.turned (by decide +kernel) (packedStencil 0 157).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 0 157).kinds (packedStencil 0 399).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_471 : Covers (packedStencil 0 471).kinds (packedStencil 0 471).rules K4Modes.m471.bad := by
  let n : GateRenaming := ⟨[3,2,1,0],[4,2,3,1,0],[4,3,1,2,0]⟩
  have first := cover0_151.turned (by decide +kernel) (packedStencil 0 151).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 0 151).kinds (packedStencil 0 471).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_472 : Covers (packedStencil 0 472).kinds (packedStencil 0 472).rules K4Modes.m472.bad := by
  let n : GateRenaming := ⟨[3,2,1,0],[5,4,2,3,1,0],[5,4,2,3,1,0]⟩
  have first := cover0_394.turned (by decide +kernel) (packedStencil 0 394).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 0 394).kinds (packedStencil 0 472).kinds) (addresses:=(wordBlock 3 6 0x13948).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
