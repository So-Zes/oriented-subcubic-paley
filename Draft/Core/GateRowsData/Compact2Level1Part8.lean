module

public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.Compact2Level0Part4
public import Draft.Core.GateRowsData.Compact2Level0Part5
public import Draft.Core.GateRowsData.gamma0betaModes
public import Draft.Core.GateSuppressedTable

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover2_1546 : Covers (packedStencil 2 1546).kinds (packedStencil 2 1546).rules gamma0betaModes.m1546.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,4],[0,2,1,3,4]⟩
  have first := cover2_612.turned (by decide +kernel) (packedStencil 2 612).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 612).kinds (packedStencil 2 1546).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_1552 : Covers (packedStencil 2 1552).kinds (packedStencil 2 1552).rules gamma0betaModes.m1552.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4,5],[0,3,2,1,4,5]⟩
  have first := cover2_606.turned (by decide +kernel) (packedStencil 2 606).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 606).kinds (packedStencil 2 1552).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_1554 : Covers (packedStencil 2 1554).kinds (packedStencil 2 1554).rules gamma0betaModes.m1554.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,4],[0,2,1,3,4]⟩
  have first := cover2_588.turned (by decide +kernel) (packedStencil 2 588).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 588).kinds (packedStencil 2 1554).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_1560 : Covers (packedStencil 2 1560).kinds (packedStencil 2 1560).rules gamma0betaModes.m1560.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,4],[0,2,1,3,4]⟩
  have first := cover2_582.turned (by decide +kernel) (packedStencil 2 582).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 582).kinds (packedStencil 2 1560).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_1568 : Covers (packedStencil 2 1568).kinds (packedStencil 2 1568).rules gamma0betaModes.m1568.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,4],[0,2,1,3,4]⟩
  have first := cover2_622.turned (by decide +kernel) (packedStencil 2 622).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 622).kinds (packedStencil 2 1568).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_1570 : Covers (packedStencil 2 1570).kinds (packedStencil 2 1570).rules gamma0betaModes.m1570.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4,5],[0,3,2,1,4,5]⟩
  have first := cover2_604.turned (by decide +kernel) (packedStencil 2 604).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 604).kinds (packedStencil 2 1570).kinds) (addresses:=(wordBlock 5 18 0xa71422d1a00e7a4860ad8a).toArray) (by decide +kernel) w hw

theorem cover2_1576 : Covers (packedStencil 2 1576).kinds (packedStencil 2 1576).rules gamma0betaModes.m1576.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4,5],[0,3,2,1,4,5]⟩
  have first := cover2_598.turned (by decide +kernel) (packedStencil 2 598).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 598).kinds (packedStencil 2 1576).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_1578 : Covers (packedStencil 2 1578).kinds (packedStencil 2 1578).rules gamma0betaModes.m1578.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4,5],[0,3,2,1,4,5]⟩
  have first := cover2_580.turned (by decide +kernel) (packedStencil 2 580).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 580).kinds (packedStencil 2 1578).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_1584 : Covers (packedStencil 2 1584).kinds (packedStencil 2 1584).rules gamma0betaModes.m1584.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,4],[0,2,1,3,4]⟩
  have first := cover2_574.turned (by decide +kernel) (packedStencil 2 574).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 574).kinds (packedStencil 2 1584).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_1594 : Covers (packedStencil 2 1594).kinds (packedStencil 2 1594).rules gamma0betaModes.m1594.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,4],[0,2,1,3,4]⟩
  have first := cover2_596.turned (by decide +kernel) (packedStencil 2 596).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 596).kinds (packedStencil 2 1594).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_1602 : Covers (packedStencil 2 1602).kinds (packedStencil 2 1602).rules gamma0betaModes.m1602.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,4],[0,2,1,3,4]⟩
  have first := cover2_572.turned (by decide +kernel) (packedStencil 2 572).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 572).kinds (packedStencil 2 1602).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_1624 : Covers (packedStencil 2 1624).kinds (packedStencil 2 1624).rules gamma0betaModes.m1624.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,4],[0,2,1,3,4]⟩
  have first := cover2_684.turned (by decide +kernel) (packedStencil 2 684).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 684).kinds (packedStencil 2 1624).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
