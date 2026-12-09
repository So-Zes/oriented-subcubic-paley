module

public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.Compact0Level0Part0
public import Draft.Core.GateRowsData.Compact0Level0Part1
public import Draft.Core.GateRowsData.Compact0Level0Part2
public import Draft.Core.GateRowsData.Compact0Level0Part3
public import Draft.Core.GateRowsData.Compact0Level0Part4
public import Draft.Core.GateRowsData.Compact0Level0Part5
public import Draft.Core.GateRowsData.gamma0betaModes
public import Draft.Core.GateSuppressedTable

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover2_44 : Covers (packedStencil 2 44).kinds (packedStencil 2 44).rules gamma0betaModes.m44.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[2,1,0,4,3],[2,1,0,4,3]⟩⟩
  apply a.covers (src:=(packedStencil 0 359).rules) (ks:=(packedStencil 0 359).kinds) (by decide +kernel) cover0_359
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 359).kinds (packedStencil 2 44).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_50 : Covers (packedStencil 2 50).kinds (packedStencil 2 50).rules gamma0betaModes.m50.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[2,1,0,4,3],[2,1,0,4,3]⟩⟩
  apply a.covers (src:=(packedStencil 0 601).rules) (ks:=(packedStencil 0 601).kinds) (by decide +kernel) cover0_601
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 601).kinds (packedStencil 2 50).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_52 : Covers (packedStencil 2 52).kinds (packedStencil 2 52).rules gamma0betaModes.m52.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[2,1,0,4,3],[2,1,0,4,3]⟩⟩
  apply a.covers (src:=(packedStencil 0 599).rules) (ks:=(packedStencil 0 599).kinds) (by decide +kernel) cover0_599
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 599).kinds (packedStencil 2 52).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_68 : Covers (packedStencil 2 68).kinds (packedStencil 2 68).rules gamma0betaModes.m68.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[2,1,0,4,3],[2,1,0,4,3]⟩⟩
  apply a.covers (src:=(packedStencil 0 439).rules) (ks:=(packedStencil 0 439).kinds) (by decide +kernel) cover0_439
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 439).kinds (packedStencil 2 68).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_70 : Covers (packedStencil 2 70).kinds (packedStencil 2 70).rules gamma0betaModes.m70.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[2,1,0,4,3],[2,1,0,4,3]⟩⟩
  apply a.covers (src:=(packedStencil 0 437).rules) (ks:=(packedStencil 0 437).kinds) (by decide +kernel) cover0_437
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 437).kinds (packedStencil 2 70).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_76 : Covers (packedStencil 2 76).kinds (packedStencil 2 76).rules gamma0betaModes.m76.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[2,1,0,4,3],[2,1,0,4,3]⟩⟩
  apply a.covers (src:=(packedStencil 0 679).rules) (ks:=(packedStencil 0 679).kinds) (by decide +kernel) cover0_679
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 679).kinds (packedStencil 2 76).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_98 : Covers (packedStencil 2 98).kinds (packedStencil 2 98).rules gamma0betaModes.m98.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[3,1,0,4,2],[2,1,4,0,3]⟩⟩
  apply a.covers (src:=(packedStencil 0 287).rules) (ks:=(packedStencil 0 287).kinds) (by decide +kernel) cover0_287
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 287).kinds (packedStencil 2 98).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_104 : Covers (packedStencil 2 104).kinds (packedStencil 2 104).rules gamma0betaModes.m104.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[3,1,0,4,2],[2,1,4,0,3]⟩⟩
  apply a.covers (src:=(packedStencil 0 529).rules) (ks:=(packedStencil 0 529).kinds) (by decide +kernel) cover0_529
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 529).kinds (packedStencil 2 104).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_106 : Covers (packedStencil 2 106).kinds (packedStencil 2 106).rules gamma0betaModes.m106.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[3,1,0,4,2],[2,1,4,0,3]⟩⟩
  apply a.covers (src:=(packedStencil 0 527).rules) (ks:=(packedStencil 0 527).kinds) (by decide +kernel) cover0_527
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 527).kinds (packedStencil 2 106).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_116 : Covers (packedStencil 2 116).kinds (packedStencil 2 116).rules gamma0betaModes.m116.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[3,1,0,4,2],[2,1,4,0,3]⟩⟩
  apply a.covers (src:=(packedStencil 0 125).rules) (ks:=(packedStencil 0 125).kinds) (by decide +kernel) cover0_125
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 125).kinds (packedStencil 2 116).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_121 : Covers (packedStencil 2 121).kinds (packedStencil 2 121).rules gamma0betaModes.m121.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[3,1,0,5,4,2],[2,1,5,0,4,3]⟩⟩
  apply a.covers (src:=(packedStencil 0 364).rules) (ks:=(packedStencil 0 364).kinds) (by decide +kernel) cover0_364
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 364).kinds (packedStencil 2 121).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_122 : Covers (packedStencil 2 122).kinds (packedStencil 2 122).rules gamma0betaModes.m122.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[3,1,0,5,4,2],[2,1,5,0,4,3]⟩⟩
  apply a.covers (src:=(packedStencil 0 367).rules) (ks:=(packedStencil 0 367).kinds) (by decide +kernel) cover0_367
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 367).kinds (packedStencil 2 122).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
