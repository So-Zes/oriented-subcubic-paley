module

public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.Compact2Level0Part2
public import Draft.Core.GateRowsData.Compact2Level0Part3
public import Draft.Core.GateRowsData.gamma0betaModes
public import Draft.Core.GateSuppressedTable

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover2_904 : Covers (packedStencil 2 904).kinds (packedStencil 2 904).rules gamma0betaModes.m904.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4,5],[0,3,2,1,4,5]⟩
  have first := cover2_444.turned (by decide +kernel) (packedStencil 2 444).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 444).kinds (packedStencil 2 904).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_906 : Covers (packedStencil 2 906).kinds (packedStencil 2 906).rules gamma0betaModes.m906.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,4],[0,2,1,3,4]⟩
  have first := cover2_426.turned (by decide +kernel) (packedStencil 2 426).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 426).kinds (packedStencil 2 906).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_910 : Covers (packedStencil 2 910).kinds (packedStencil 2 910).rules gamma0betaModes.m910.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,4],[0,2,1,3,4]⟩
  have first := cover2_438.turned (by decide +kernel) (packedStencil 2 438).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 438).kinds (packedStencil 2 910).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_912 : Covers (packedStencil 2 912).kinds (packedStencil 2 912).rules gamma0betaModes.m912.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,4],[0,2,1,3,4]⟩
  have first := cover2_420.turned (by decide +kernel) (packedStencil 2 420).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 420).kinds (packedStencil 2 912).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_920 : Covers (packedStencil 2 920).kinds (packedStencil 2 920).rules gamma0betaModes.m920.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,4],[0,2,1,3,4]⟩
  have first := cover2_460.turned (by decide +kernel) (packedStencil 2 460).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 460).kinds (packedStencil 2 920).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_922 : Covers (packedStencil 2 922).kinds (packedStencil 2 922).rules gamma0betaModes.m922.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4,5],[0,3,2,1,4,5]⟩
  have first := cover2_442.turned (by decide +kernel) (packedStencil 2 442).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 442).kinds (packedStencil 2 922).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_924 : Covers (packedStencil 2 924).kinds (packedStencil 2 924).rules gamma0betaModes.m924.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,4],[0,2,1,3,4]⟩
  have first := cover2_424.turned (by decide +kernel) (packedStencil 2 424).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 424).kinds (packedStencil 2 924).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_928 : Covers (packedStencil 2 928).kinds (packedStencil 2 928).rules gamma0betaModes.m928.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4,5],[0,3,2,1,4,5]⟩
  have first := cover2_436.turned (by decide +kernel) (packedStencil 2 436).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 436).kinds (packedStencil 2 928).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_930 : Covers (packedStencil 2 930).kinds (packedStencil 2 930).rules gamma0betaModes.m930.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4,5],[0,3,2,1,4,5]⟩
  have first := cover2_418.turned (by decide +kernel) (packedStencil 2 418).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 418).kinds (packedStencil 2 930).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_936 : Covers (packedStencil 2 936).kinds (packedStencil 2 936).rules gamma0betaModes.m936.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,4],[0,2,1,3,4]⟩
  have first := cover2_412.turned (by decide +kernel) (packedStencil 2 412).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 412).kinds (packedStencil 2 936).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_946 : Covers (packedStencil 2 946).kinds (packedStencil 2 946).rules gamma0betaModes.m946.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,4],[0,2,1,3,4]⟩
  have first := cover2_434.turned (by decide +kernel) (packedStencil 2 434).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 434).kinds (packedStencil 2 946).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_948 : Covers (packedStencil 2 948).kinds (packedStencil 2 948).rules gamma0betaModes.m948.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,4],[0,2,1,3,4]⟩
  have first := cover2_416.turned (by decide +kernel) (packedStencil 2 416).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 416).kinds (packedStencil 2 948).kinds) (addresses:=(wordBlock 2 3 0x6).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
