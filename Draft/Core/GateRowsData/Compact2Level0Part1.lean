module

public import Draft.Core.GateOrbitSupply
public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.GammaIrreducible1Book
public import Draft.Core.GateRowsData.GammaIrreducible1Expansion
public import Draft.Core.GateRowsData.GammaIrreducible2Book
public import Draft.Core.GateRowsData.GammaIrreducible2Expansion
public import Draft.Core.GateRowsData.GammaPrefixChecks
public import Draft.Core.GateRowsData.gamma0betaModes
public import Draft.Core.GateSuppressedTable

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover2_332 : Covers (packedStencil 2 332).kinds (packedStencil 2 332).rules gamma0betaModes.m332.bad := by
  have tmp : Covers (packedStencil 2 332).kinds (packedStencil 2 332).rules GammaIrreducible1Expanded.m332.bad := by
    rw [←GammaIrreducible1Expansion.expand332]
    change Covers (packedStencil 2 332).kinds (packedStencil 2 332).rules (signedOrbit (packedStencil 2 332).kinds GammaIrreducible1Modes.m332.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible1Modes.m332) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible1Book.complete332
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_337 : Covers (packedStencil 2 337).kinds (packedStencil 2 337).rules gamma0betaModes.m337.bad := by
  have tmp : Covers (packedStencil 2 337).kinds (packedStencil 2 337).rules GammaIrreducible1Expanded.m337.bad := by
    rw [←GammaIrreducible1Expansion.expand337]
    change Covers (packedStencil 2 337).kinds (packedStencil 2 337).rules (signedOrbit (packedStencil 2 337).kinds GammaIrreducible1Modes.m337.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible1Modes.m337) (pre:=[.tip]) (ids:=GammaPrefixes.p3)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p3_complete
    · exact GammaIrreducible1Book.complete337
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_338 : Covers (packedStencil 2 338).kinds (packedStencil 2 338).rules gamma0betaModes.m338.bad := by
  have tmp : Covers (packedStencil 2 338).kinds (packedStencil 2 338).rules GammaIrreducible1Expanded.m338.bad := by
    rw [←GammaIrreducible1Expansion.expand338]
    change Covers (packedStencil 2 338).kinds (packedStencil 2 338).rules (signedOrbit (packedStencil 2 338).kinds GammaIrreducible1Modes.m338.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible1Modes.m338) (pre:=[.tip,.run]) (ids:=GammaPrefixes.p32)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p32_complete
    · exact GammaIrreducible1Book.complete338
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_340 : Covers (packedStencil 2 340).kinds (packedStencil 2 340).rules gamma0betaModes.m340.bad := by
  have tmp : Covers (packedStencil 2 340).kinds (packedStencil 2 340).rules GammaIrreducible1Expanded.m340.bad := by
    rw [←GammaIrreducible1Expansion.expand340]
    change Covers (packedStencil 2 340).kinds (packedStencil 2 340).rules (signedOrbit (packedStencil 2 340).kinds GammaIrreducible1Modes.m340.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible1Modes.m340) (pre:=[.tip,.mark]) (ids:=GammaPrefixes.p31)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p31_complete
    · exact GammaIrreducible1Book.complete340
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 2 3 0x24).toArray) (by decide +kernel) w hw

theorem cover2_346 : Covers (packedStencil 2 346).kinds (packedStencil 2 346).rules gamma0betaModes.m346.bad := by
  have tmp : Covers (packedStencil 2 346).kinds (packedStencil 2 346).rules GammaIrreducible1Expanded.m346.bad := by
    rw [←GammaIrreducible1Expansion.expand346]
    change Covers (packedStencil 2 346).kinds (packedStencil 2 346).rules (signedOrbit (packedStencil 2 346).kinds GammaIrreducible1Modes.m346.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible1Modes.m346) (pre:=[.tip,.mark]) (ids:=GammaPrefixes.p31)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p31_complete
    · exact GammaIrreducible1Book.complete346
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 2 3 0x24).toArray) (by decide +kernel) w hw

theorem cover2_348 : Covers (packedStencil 2 348).kinds (packedStencil 2 348).rules gamma0betaModes.m348.bad := by
  have tmp : Covers (packedStencil 2 348).kinds (packedStencil 2 348).rules GammaIrreducible1Expanded.m348.bad := by
    rw [←GammaIrreducible1Expansion.expand348]
    change Covers (packedStencil 2 348).kinds (packedStencil 2 348).rules (signedOrbit (packedStencil 2 348).kinds GammaIrreducible1Modes.m348.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible1Modes.m348) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible1Book.complete348
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_355 : Covers (packedStencil 2 355).kinds (packedStencil 2 355).rules gamma0betaModes.m355.bad := by
  have tmp : Covers (packedStencil 2 355).kinds (packedStencil 2 355).rules GammaIrreducible1Expanded.m355.bad := by
    rw [←GammaIrreducible1Expansion.expand355]
    change Covers (packedStencil 2 355).kinds (packedStencil 2 355).rules (signedOrbit (packedStencil 2 355).kinds GammaIrreducible1Modes.m355.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible1Modes.m355) (pre:=[.tip]) (ids:=GammaPrefixes.p3)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p3_complete
    · exact GammaIrreducible1Book.complete355
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_356 : Covers (packedStencil 2 356).kinds (packedStencil 2 356).rules gamma0betaModes.m356.bad := by
  have tmp : Covers (packedStencil 2 356).kinds (packedStencil 2 356).rules GammaIrreducible1Expanded.m356.bad := by
    rw [←GammaIrreducible1Expansion.expand356]
    change Covers (packedStencil 2 356).kinds (packedStencil 2 356).rules (signedOrbit (packedStencil 2 356).kinds GammaIrreducible1Modes.m356.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible1Modes.m356) (pre:=[.tip,.run]) (ids:=GammaPrefixes.p32)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p32_complete
    · exact GammaIrreducible1Book.complete356
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 2 3 0x18).toArray) (by decide +kernel) w hw

theorem cover2_358 : Covers (packedStencil 2 358).kinds (packedStencil 2 358).rules gamma0betaModes.m358.bad := by
  have tmp : Covers (packedStencil 2 358).kinds (packedStencil 2 358).rules GammaIrreducible2Expanded.m358.bad := by
    rw [←GammaIrreducible2Expansion.expand358]
    change Covers (packedStencil 2 358).kinds (packedStencil 2 358).rules (signedOrbit (packedStencil 2 358).kinds GammaIrreducible2Modes.m358.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible2Modes.m358) (pre:=[.tip,.mark]) (ids:=GammaPrefixes.p31)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p31_complete
    · exact GammaIrreducible2Book.complete358
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_361 : Covers (packedStencil 2 361).kinds (packedStencil 2 361).rules gamma0betaModes.m361.bad := by
  have tmp : Covers (packedStencil 2 361).kinds (packedStencil 2 361).rules GammaIrreducible2Expanded.m361.bad := by
    rw [←GammaIrreducible2Expansion.expand361]
    change Covers (packedStencil 2 361).kinds (packedStencil 2 361).rules (signedOrbit (packedStencil 2 361).kinds GammaIrreducible2Modes.m361.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible2Modes.m361) (pre:=[.tip]) (ids:=GammaPrefixes.p3)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p3_complete
    · exact GammaIrreducible2Book.complete361
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_362 : Covers (packedStencil 2 362).kinds (packedStencil 2 362).rules gamma0betaModes.m362.bad := by
  have tmp : Covers (packedStencil 2 362).kinds (packedStencil 2 362).rules GammaIrreducible2Expanded.m362.bad := by
    rw [←GammaIrreducible2Expansion.expand362]
    change Covers (packedStencil 2 362).kinds (packedStencil 2 362).rules (signedOrbit (packedStencil 2 362).kinds GammaIrreducible2Modes.m362.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible2Modes.m362) (pre:=[.tip,.run]) (ids:=GammaPrefixes.p32)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p32_complete
    · exact GammaIrreducible2Book.complete362
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_363 : Covers (packedStencil 2 363).kinds (packedStencil 2 363).rules gamma0betaModes.m363.bad := by
  have tmp : Covers (packedStencil 2 363).kinds (packedStencil 2 363).rules GammaIrreducible2Expanded.m363.bad := by
    rw [←GammaIrreducible2Expansion.expand363]
    change Covers (packedStencil 2 363).kinds (packedStencil 2 363).rules (signedOrbit (packedStencil 2 363).kinds GammaIrreducible2Modes.m363.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible2Modes.m363) (pre:=[.tip]) (ids:=GammaPrefixes.p3)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p3_complete
    · exact GammaIrreducible2Book.complete363
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 0 3 0x0).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
