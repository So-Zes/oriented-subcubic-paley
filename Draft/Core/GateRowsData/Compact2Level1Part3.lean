module

public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.Compact2Level0Part0
public import Draft.Core.GateRowsData.gamma0betaModes
public import Draft.Core.GateSuppressedTable

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover2_746 : Covers (packedStencil 2 746).kinds (packedStencil 2 746).rules gamma0betaModes.m746.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4],[0,3,2,1,4]⟩
  have first := cover2_318.turned (by decide +kernel) (packedStencil 2 318).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 318).kinds (packedStencil 2 746).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_754 : Covers (packedStencil 2 754).kinds (packedStencil 2 754).rules gamma0betaModes.m754.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4],[0,3,2,1,4]⟩
  have first := cover2_294.turned (by decide +kernel) (packedStencil 2 294).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 294).kinds (packedStencil 2 754).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_764 : Covers (packedStencil 2 764).kinds (packedStencil 2 764).rules gamma0betaModes.m764.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4],[0,3,2,1,4]⟩
  have first := cover2_316.turned (by decide +kernel) (packedStencil 2 316).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 316).kinds (packedStencil 2 764).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_770 : Covers (packedStencil 2 770).kinds (packedStencil 2 770).rules gamma0betaModes.m770.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,4,3,2,1,5],[0,4,3,2,1,5]⟩
  have first := cover2_310.turned (by decide +kernel) (packedStencil 2 310).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 310).kinds (packedStencil 2 770).kinds) (addresses:=(wordBlock 4 15 0x10268abde3c4957).toArray) (by decide +kernel) w hw

theorem cover2_772 : Covers (packedStencil 2 772).kinds (packedStencil 2 772).rules gamma0betaModes.m772.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,4,3,2,1,5],[0,4,3,2,1,5]⟩
  have first := cover2_292.turned (by decide +kernel) (packedStencil 2 292).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 292).kinds (packedStencil 2 772).kinds) (addresses:=(wordBlock 4 9 0x12478356).toArray) (by decide +kernel) w hw

theorem cover2_778 : Covers (packedStencil 2 778).kinds (packedStencil 2 778).rules gamma0betaModes.m778.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,4,3,2,1,5],[0,4,3,2,1,5]⟩
  have first := cover2_286.turned (by decide +kernel) (packedStencil 2 286).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 286).kinds (packedStencil 2 778).kinds) (addresses:=(wordBlock 6 42 0x60c710804214b4c994d7a18a4a0f45259865b74a98c5239dc39f5da829415).toArray) (by decide +kernel) w hw

theorem cover2_780 : Covers (packedStencil 2 780).kinds (packedStencil 2 780).rules gamma0betaModes.m780.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4],[0,3,2,1,4]⟩
  have first := cover2_268.turned (by decide +kernel) (packedStencil 2 268).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 268).kinds (packedStencil 2 780).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_788 : Covers (packedStencil 2 788).kinds (packedStencil 2 788).rules gamma0betaModes.m788.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4],[0,3,2,1,4]⟩
  have first := cover2_308.turned (by decide +kernel) (packedStencil 2 308).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 308).kinds (packedStencil 2 788).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_794 : Covers (packedStencil 2 794).kinds (packedStencil 2 794).rules gamma0betaModes.m794.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4],[0,3,2,1,4]⟩
  have first := cover2_302.turned (by decide +kernel) (packedStencil 2 302).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 302).kinds (packedStencil 2 794).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_796 : Covers (packedStencil 2 796).kinds (packedStencil 2 796).rules gamma0betaModes.m796.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,4,3,2,1,5],[0,4,3,2,1,5]⟩
  have first := cover2_284.turned (by decide +kernel) (packedStencil 2 284).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 284).kinds (packedStencil 2 796).kinds) (addresses:=(wordBlock 3 6 0x2888b).toArray) (by decide +kernel) w hw

theorem cover2_802 : Covers (packedStencil 2 802).kinds (packedStencil 2 802).rules gamma0betaModes.m802.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4],[0,3,2,1,4]⟩
  have first := cover2_278.turned (by decide +kernel) (packedStencil 2 278).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 278).kinds (packedStencil 2 802).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_804 : Covers (packedStencil 2 804).kinds (packedStencil 2 804).rules gamma0betaModes.m804.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4],[0,3,2,1,4]⟩
  have first := cover2_260.turned (by decide +kernel) (packedStencil 2 260).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 260).kinds (packedStencil 2 804).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
