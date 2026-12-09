module

public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.Compact2Level0Part5
public import Draft.Core.GateRowsData.gamma0betaModes
public import Draft.Core.GateSuppressedTable

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover2_1630 : Covers (packedStencil 2 1630).kinds (packedStencil 2 1630).rules gamma0betaModes.m1630.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,4],[0,2,1,3,4]⟩
  have first := cover2_678.turned (by decide +kernel) (packedStencil 2 678).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 678).kinds (packedStencil 2 1630).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_1632 : Covers (packedStencil 2 1632).kinds (packedStencil 2 1632).rules gamma0betaModes.m1632.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,4],[0,2,1,3,4]⟩
  have first := cover2_660.turned (by decide +kernel) (packedStencil 2 660).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 660).kinds (packedStencil 2 1632).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_1648 : Covers (packedStencil 2 1648).kinds (packedStencil 2 1648).rules gamma0betaModes.m1648.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,4],[0,2,1,3,4]⟩
  have first := cover2_676.turned (by decide +kernel) (packedStencil 2 676).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 676).kinds (packedStencil 2 1648).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_1650 : Covers (packedStencil 2 1650).kinds (packedStencil 2 1650).rules gamma0betaModes.m1650.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,4],[0,2,1,3,4]⟩
  have first := cover2_658.turned (by decide +kernel) (packedStencil 2 658).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 658).kinds (packedStencil 2 1650).kinds) (addresses:=(wordBlock 2 3 0x9).toArray) (by decide +kernel) w hw

theorem cover2_1656 : Covers (packedStencil 2 1656).kinds (packedStencil 2 1656).rules gamma0betaModes.m1656.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,4],[0,2,1,3,4]⟩
  have first := cover2_652.turned (by decide +kernel) (packedStencil 2 652).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 652).kinds (packedStencil 2 1656).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
