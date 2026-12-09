module

public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.Compact2Level0Part1
public import Draft.Core.GateRowsData.Compact2Level0Part2
public import Draft.Core.GateRowsData.Compact2Level0Part3
public import Draft.Core.GateRowsData.Compact2Level0Part4
public import Draft.Core.GateRowsData.gamma0betaModes
public import Draft.Core.GateSuppressedTable

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover2_850 : Covers (packedStencil 2 850).kinds (packedStencil 2 850).rules gamma0betaModes.m850.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,4,3,2,1,5,6],[0,4,3,2,1,5,6]⟩
  have first := cover2_364.turned (by decide +kernel) (packedStencil 2 364).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 364).kinds (packedStencil 2 850).kinds) (addresses:=(wordBlock 5 30 0xa41802279f135599b899095f6ad7433a972f4).toArray) (by decide +kernel) w hw

theorem cover2_852 : Covers (packedStencil 2 852).kinds (packedStencil 2 852).rules gamma0betaModes.m852.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4,5],[0,3,2,1,4,5]⟩
  have first := cover2_346.turned (by decide +kernel) (packedStencil 2 346).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 346).kinds (packedStencil 2 852).kinds) (addresses:=(wordBlock 2 3 0x9).toArray) (by decide +kernel) w hw

theorem cover2_856 : Covers (packedStencil 2 856).kinds (packedStencil 2 856).rules gamma0betaModes.m856.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4,5],[0,3,2,1,4,5]⟩
  have first := cover2_358.turned (by decide +kernel) (packedStencil 2 358).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 358).kinds (packedStencil 2 856).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_858 : Covers (packedStencil 2 858).kinds (packedStencil 2 858).rules gamma0betaModes.m858.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4,5],[0,3,2,1,4,5]⟩
  have first := cover2_340.turned (by decide +kernel) (packedStencil 2 340).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 340).kinds (packedStencil 2 858).kinds) (addresses:=(wordBlock 2 3 0x6).toArray) (by decide +kernel) w hw

theorem cover2_866 : Covers (packedStencil 2 866).kinds (packedStencil 2 866).rules gamma0betaModes.m866.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,4],[0,2,1,3,4]⟩
  have first := cover2_380.turned (by decide +kernel) (packedStencil 2 380).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 380).kinds (packedStencil 2 866).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_868 : Covers (packedStencil 2 868).kinds (packedStencil 2 868).rules gamma0betaModes.m868.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4,5],[0,3,2,1,4,5]⟩
  have first := cover2_362.turned (by decide +kernel) (packedStencil 2 362).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 362).kinds (packedStencil 2 868).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_874 : Covers (packedStencil 2 874).kinds (packedStencil 2 874).rules gamma0betaModes.m874.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4,5],[0,3,2,1,4,5]⟩
  have first := cover2_356.turned (by decide +kernel) (packedStencil 2 356).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 356).kinds (packedStencil 2 874).kinds) (addresses:=(wordBlock 2 3 0x21).toArray) (by decide +kernel) w hw

theorem cover2_876 : Covers (packedStencil 2 876).kinds (packedStencil 2 876).rules gamma0betaModes.m876.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4,5],[0,3,2,1,4,5]⟩
  have first := cover2_338.turned (by decide +kernel) (packedStencil 2 338).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 338).kinds (packedStencil 2 876).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_882 : Covers (packedStencil 2 882).kinds (packedStencil 2 882).rules gamma0betaModes.m882.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,4],[0,2,1,3,4]⟩
  have first := cover2_332.turned (by decide +kernel) (packedStencil 2 332).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 332).kinds (packedStencil 2 882).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_896 : Covers (packedStencil 2 896).kinds (packedStencil 2 896).rules gamma0betaModes.m896.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,4],[0,2,1,3,4]⟩
  have first := cover2_468.turned (by decide +kernel) (packedStencil 2 468).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 468).kinds (packedStencil 2 896).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_898 : Covers (packedStencil 2 898).kinds (packedStencil 2 898).rules gamma0betaModes.m898.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,4],[0,2,1,3,4]⟩
  have first := cover2_450.turned (by decide +kernel) (packedStencil 2 450).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 450).kinds (packedStencil 2 898).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_902 : Covers (packedStencil 2 902).kinds (packedStencil 2 902).rules gamma0betaModes.m902.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,4],[0,2,1,3,4]⟩
  have first := cover2_462.turned (by decide +kernel) (packedStencil 2 462).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 462).kinds (packedStencil 2 902).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
