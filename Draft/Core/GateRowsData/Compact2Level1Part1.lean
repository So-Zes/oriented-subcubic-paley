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

theorem cover2_124 : Covers (packedStencil 2 124).kinds (packedStencil 2 124).rules gamma0betaModes.m124.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[3,1,0,5,4,2],[2,1,5,0,4,3]⟩⟩
  apply a.covers (src:=(packedStencil 0 365).rules) (ks:=(packedStencil 0 365).kinds) (by decide +kernel) cover0_365
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 365).kinds (packedStencil 2 124).kinds) (addresses:=(wordBlock 3 6 0x2c688).toArray) (by decide +kernel) w hw

theorem cover2_128 : Covers (packedStencil 2 128).kinds (packedStencil 2 128).rules gamma0betaModes.m128.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[2,0,4,3,1],[1,4,0,3,2]⟩⟩
  apply a.covers (src:=(packedStencil 0 609).rules) (ks:=(packedStencil 0 609).kinds) (by decide +kernel) cover0_609
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 609).kinds (packedStencil 2 128).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_130 : Covers (packedStencil 2 130).kinds (packedStencil 2 130).rules gamma0betaModes.m130.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[3,1,0,5,4,2],[2,1,5,0,4,3]⟩⟩
  apply a.covers (src:=(packedStencil 0 607).rules) (ks:=(packedStencil 0 607).kinds) (by decide +kernel) cover0_607
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 607).kinds (packedStencil 2 130).kinds) (addresses:=(wordBlock 3 6 0x1ca0a).toArray) (by decide +kernel) w hw

theorem cover2_132 : Covers (packedStencil 2 132).kinds (packedStencil 2 132).rules gamma0betaModes.m132.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[2,0,4,3,1],[1,4,0,3,2]⟩⟩
  apply a.covers (src:=(packedStencil 0 605).rules) (ks:=(packedStencil 0 605).kinds) (by decide +kernel) cover0_605
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 605).kinds (packedStencil 2 132).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_140 : Covers (packedStencil 2 140).kinds (packedStencil 2 140).rules gamma0betaModes.m140.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[3,1,0,4,2],[2,1,4,0,3]⟩⟩
  apply a.covers (src:=(packedStencil 0 205).rules) (ks:=(packedStencil 0 205).kinds) (by decide +kernel) cover0_205
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 205).kinds (packedStencil 2 140).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_142 : Covers (packedStencil 2 142).kinds (packedStencil 2 142).rules gamma0betaModes.m142.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[3,1,0,4,2],[2,1,4,0,3]⟩⟩
  apply a.covers (src:=(packedStencil 0 203).rules) (ks:=(packedStencil 0 203).kinds) (by decide +kernel) cover0_203
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 203).kinds (packedStencil 2 142).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_146 : Covers (packedStencil 2 146).kinds (packedStencil 2 146).rules gamma0betaModes.m146.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[2,0,4,3,1],[1,4,0,3,2]⟩⟩
  apply a.covers (src:=(packedStencil 0 447).rules) (ks:=(packedStencil 0 447).kinds) (by decide +kernel) cover0_447
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 447).kinds (packedStencil 2 146).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_148 : Covers (packedStencil 2 148).kinds (packedStencil 2 148).rules gamma0betaModes.m148.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[3,1,0,5,4,2],[2,1,5,0,4,3]⟩⟩
  apply a.covers (src:=(packedStencil 0 445).rules) (ks:=(packedStencil 0 445).kinds) (by decide +kernel) cover0_445
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 445).kinds (packedStencil 2 148).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_150 : Covers (packedStencil 2 150).kinds (packedStencil 2 150).rules gamma0betaModes.m150.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[2,0,4,3,1],[1,4,0,3,2]⟩⟩
  apply a.covers (src:=(packedStencil 0 443).rules) (ks:=(packedStencil 0 443).kinds) (by decide +kernel) cover0_443
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 443).kinds (packedStencil 2 150).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_154 : Covers (packedStencil 2 154).kinds (packedStencil 2 154).rules gamma0betaModes.m154.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[2,0,4,3,1],[1,4,0,3,2]⟩⟩
  apply a.covers (src:=(packedStencil 0 687).rules) (ks:=(packedStencil 0 687).kinds) (by decide +kernel) cover0_687
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 687).kinds (packedStencil 2 154).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_156 : Covers (packedStencil 2 156).kinds (packedStencil 2 156).rules gamma0betaModes.m156.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[2,0,4,3,1],[1,4,0,3,2]⟩⟩
  apply a.covers (src:=(packedStencil 0 685).rules) (ks:=(packedStencil 0 685).kinds) (by decide +kernel) cover0_685
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 685).kinds (packedStencil 2 156).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_176 : Covers (packedStencil 2 176).kinds (packedStencil 2 176).rules gamma0betaModes.m176.bad := by
  let a : Suppression := ⟨0,4,1,0,⟨[2,1,0,3,0],[3,1,0,4,2],[2,1,4,0,3]⟩⟩
  apply a.covers (src:=(packedStencil 0 295).rules) (ks:=(packedStencil 0 295).kinds) (by decide +kernel) cover0_295
  intro w hw
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 295).kinds (packedStencil 2 176).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
