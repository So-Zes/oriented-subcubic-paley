module

public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.Compact2Level0Part1
public import Draft.Core.GateRowsData.Compact2Level0Part2
public import Draft.Core.GateRowsData.gamma0betaModes
public import Draft.Core.GateSuppressedTable

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover2_818 : Covers (packedStencil 2 818).kinds (packedStencil 2 818).rules gamma0betaModes.m818.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,4],[0,2,1,3,4]⟩
  have first := cover2_396.turned (by decide +kernel) (packedStencil 2 396).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 396).kinds (packedStencil 2 818).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_823 : Covers (packedStencil 2 823).kinds (packedStencil 2 823).rules gamma0betaModes.m823.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4,5],[0,3,2,1,4,5]⟩
  have first := cover2_363.turned (by decide +kernel) (packedStencil 2 363).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 363).kinds (packedStencil 2 823).kinds) (addresses:=(wordBlock 0 1 0x0).toArray) (by decide +kernel) w hw

theorem cover2_824 : Covers (packedStencil 2 824).kinds (packedStencil 2 824).rules gamma0betaModes.m824.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4,5],[0,3,2,1,4,5]⟩
  have first := cover2_390.turned (by decide +kernel) (packedStencil 2 390).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 390).kinds (packedStencil 2 824).kinds) (addresses:=(wordBlock 3 7 0x53970).toArray) (by decide +kernel) w hw

theorem cover2_826 : Covers (packedStencil 2 826).kinds (packedStencil 2 826).rules gamma0betaModes.m826.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4,5],[0,3,2,1,4,5]⟩
  have first := cover2_372.turned (by decide +kernel) (packedStencil 2 372).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 372).kinds (packedStencil 2 826).kinds) (addresses:=(wordBlock 0 1 0x0).toArray) (by decide +kernel) w hw

theorem cover2_832 : Covers (packedStencil 2 832).kinds (packedStencil 2 832).rules gamma0betaModes.m832.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4,5],[0,3,2,1,4,5]⟩
  have first := cover2_366.turned (by decide +kernel) (packedStencil 2 366).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 366).kinds (packedStencil 2 832).kinds) (addresses:=(wordBlock 2 3 0x21).toArray) (by decide +kernel) w hw

theorem cover2_834 : Covers (packedStencil 2 834).kinds (packedStencil 2 834).rules gamma0betaModes.m834.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,4],[0,2,1,3,4]⟩
  have first := cover2_348.turned (by decide +kernel) (packedStencil 2 348).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 348).kinds (packedStencil 2 834).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_841 : Covers (packedStencil 2 841).kinds (packedStencil 2 841).rules gamma0betaModes.m841.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4,5],[0,3,2,1,4,5]⟩
  have first := cover2_361.turned (by decide +kernel) (packedStencil 2 361).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 361).kinds (packedStencil 2 841).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_842 : Covers (packedStencil 2 842).kinds (packedStencil 2 842).rules gamma0betaModes.m842.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4,5],[0,3,2,1,4,5]⟩
  have first := cover2_388.turned (by decide +kernel) (packedStencil 2 388).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 388).kinds (packedStencil 2 842).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_844 : Covers (packedStencil 2 844).kinds (packedStencil 2 844).rules gamma0betaModes.m844.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4,5],[0,3,2,1,4,5]⟩
  have first := cover2_370.turned (by decide +kernel) (packedStencil 2 370).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 370).kinds (packedStencil 2 844).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_847 : Covers (packedStencil 2 847).kinds (packedStencil 2 847).rules gamma0betaModes.m847.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4,5],[0,3,2,1,4,5]⟩
  have first := cover2_355.turned (by decide +kernel) (packedStencil 2 355).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 355).kinds (packedStencil 2 847).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_848 : Covers (packedStencil 2 848).kinds (packedStencil 2 848).rules gamma0betaModes.m848.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4,5],[0,3,2,1,4,5]⟩
  have first := cover2_382.turned (by decide +kernel) (packedStencil 2 382).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 382).kinds (packedStencil 2 848).kinds) (addresses:=(wordBlock 2 3 0x12).toArray) (by decide +kernel) w hw

theorem cover2_849 : Covers (packedStencil 2 849).kinds (packedStencil 2 849).rules gamma0betaModes.m849.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4,5],[0,3,2,1,4,5]⟩
  have first := cover2_337.turned (by decide +kernel) (packedStencil 2 337).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 337).kinds (packedStencil 2 849).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
