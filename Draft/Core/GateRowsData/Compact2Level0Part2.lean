module

public import Draft.Core.GateOrbitSupply
public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.GammaIrreducible2Book
public import Draft.Core.GateRowsData.GammaIrreducible2Expansion
public import Draft.Core.GateRowsData.GammaIrreducible3Book
public import Draft.Core.GateRowsData.GammaIrreducible3Expansion
public import Draft.Core.GateRowsData.GammaPrefixChecks
public import Draft.Core.GateRowsData.gamma0betaModes
public import Draft.Core.GateSuppressedTable

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover2_364 : Covers (packedStencil 2 364).kinds (packedStencil 2 364).rules gamma0betaModes.m364.bad := by
  have tmp : Covers (packedStencil 2 364).kinds (packedStencil 2 364).rules GammaIrreducible2Expanded.m364.bad := by
    rw [←GammaIrreducible2Expansion.expand364]
    change Covers (packedStencil 2 364).kinds (packedStencil 2 364).rules (signedOrbit (packedStencil 2 364).kinds GammaIrreducible2Modes.m364.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible2Modes.m364) (pre:=[.tip,.mark]) (ids:=GammaPrefixes.p31)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p31_complete
    · exact GammaIrreducible2Book.complete364
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 5 36 0xe671ab568c5a928ee359bca2e69483deb389c1e730820).toArray) (by decide +kernel) w hw

theorem cover2_366 : Covers (packedStencil 2 366).kinds (packedStencil 2 366).rules gamma0betaModes.m366.bad := by
  have tmp : Covers (packedStencil 2 366).kinds (packedStencil 2 366).rules GammaIrreducible2Expanded.m366.bad := by
    rw [←GammaIrreducible2Expansion.expand366]
    change Covers (packedStencil 2 366).kinds (packedStencil 2 366).rules (signedOrbit (packedStencil 2 366).kinds GammaIrreducible2Modes.m366.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible2Modes.m366) (pre:=[.tip,.run]) (ids:=GammaPrefixes.p32)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p32_complete
    · exact GammaIrreducible2Book.complete366
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 2 3 0x18).toArray) (by decide +kernel) w hw

theorem cover2_370 : Covers (packedStencil 2 370).kinds (packedStencil 2 370).rules gamma0betaModes.m370.bad := by
  have tmp : Covers (packedStencil 2 370).kinds (packedStencil 2 370).rules GammaIrreducible2Expanded.m370.bad := by
    rw [←GammaIrreducible2Expansion.expand370]
    change Covers (packedStencil 2 370).kinds (packedStencil 2 370).rules (signedOrbit (packedStencil 2 370).kinds GammaIrreducible2Modes.m370.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible2Modes.m370) (pre:=[.tip,.mark]) (ids:=GammaPrefixes.p31)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p31_complete
    · exact GammaIrreducible2Book.complete370
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_372 : Covers (packedStencil 2 372).kinds (packedStencil 2 372).rules gamma0betaModes.m372.bad := by
  have tmp : Covers (packedStencil 2 372).kinds (packedStencil 2 372).rules GammaIrreducible2Expanded.m372.bad := by
    rw [←GammaIrreducible2Expansion.expand372]
    change Covers (packedStencil 2 372).kinds (packedStencil 2 372).rules (signedOrbit (packedStencil 2 372).kinds GammaIrreducible2Modes.m372.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible2Modes.m372) (pre:=[.tip,.mark]) (ids:=GammaPrefixes.p31)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p31_complete
    · exact GammaIrreducible2Book.complete372
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 0 3 0x0).toArray) (by decide +kernel) w hw

theorem cover2_380 : Covers (packedStencil 2 380).kinds (packedStencil 2 380).rules gamma0betaModes.m380.bad := by
  have tmp : Covers (packedStencil 2 380).kinds (packedStencil 2 380).rules GammaIrreducible2Expanded.m380.bad := by
    rw [←GammaIrreducible2Expansion.expand380]
    change Covers (packedStencil 2 380).kinds (packedStencil 2 380).rules (signedOrbit (packedStencil 2 380).kinds GammaIrreducible2Modes.m380.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible2Modes.m380) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible2Book.complete380
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_382 : Covers (packedStencil 2 382).kinds (packedStencil 2 382).rules gamma0betaModes.m382.bad := by
  have tmp : Covers (packedStencil 2 382).kinds (packedStencil 2 382).rules GammaIrreducible2Expanded.m382.bad := by
    rw [←GammaIrreducible2Expansion.expand382]
    change Covers (packedStencil 2 382).kinds (packedStencil 2 382).rules (signedOrbit (packedStencil 2 382).kinds GammaIrreducible2Modes.m382.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible2Modes.m382) (pre:=[.tip,.mark]) (ids:=GammaPrefixes.p31)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p31_complete
    · exact GammaIrreducible2Book.complete382
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 2 3 0x24).toArray) (by decide +kernel) w hw

theorem cover2_388 : Covers (packedStencil 2 388).kinds (packedStencil 2 388).rules gamma0betaModes.m388.bad := by
  have tmp : Covers (packedStencil 2 388).kinds (packedStencil 2 388).rules GammaIrreducible3Expanded.m388.bad := by
    rw [←GammaIrreducible3Expansion.expand388]
    change Covers (packedStencil 2 388).kinds (packedStencil 2 388).rules (signedOrbit (packedStencil 2 388).kinds GammaIrreducible3Modes.m388.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible3Modes.m388) (pre:=[.tip,.mark]) (ids:=GammaPrefixes.p31)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p31_complete
    · exact GammaIrreducible3Book.complete388
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_390 : Covers (packedStencil 2 390).kinds (packedStencil 2 390).rules gamma0betaModes.m390.bad := by
  have tmp : Covers (packedStencil 2 390).kinds (packedStencil 2 390).rules GammaIrreducible3Expanded.m390.bad := by
    rw [←GammaIrreducible3Expansion.expand390]
    change Covers (packedStencil 2 390).kinds (packedStencil 2 390).rules (signedOrbit (packedStencil 2 390).kinds GammaIrreducible3Modes.m390.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible3Modes.m390) (pre:=[.tip,.mark]) (ids:=GammaPrefixes.p31)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p31_complete
    · exact GammaIrreducible3Book.complete390
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 3 21 0x3ca982b3a21ac688).toArray) (by decide +kernel) w hw

theorem cover2_396 : Covers (packedStencil 2 396).kinds (packedStencil 2 396).rules gamma0betaModes.m396.bad := by
  have tmp : Covers (packedStencil 2 396).kinds (packedStencil 2 396).rules GammaIrreducible3Expanded.m396.bad := by
    rw [←GammaIrreducible3Expansion.expand396]
    change Covers (packedStencil 2 396).kinds (packedStencil 2 396).rules (signedOrbit (packedStencil 2 396).kinds GammaIrreducible3Modes.m396.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible3Modes.m396) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible3Book.complete396
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_410 : Covers (packedStencil 2 410).kinds (packedStencil 2 410).rules gamma0betaModes.m410.bad := by
  have tmp : Covers (packedStencil 2 410).kinds (packedStencil 2 410).rules GammaIrreducible3Expanded.m410.bad := by
    rw [←GammaIrreducible3Expansion.expand410]
    change Covers (packedStencil 2 410).kinds (packedStencil 2 410).rules (signedOrbit (packedStencil 2 410).kinds GammaIrreducible3Modes.m410.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible3Modes.m410) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible3Book.complete410
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_412 : Covers (packedStencil 2 412).kinds (packedStencil 2 412).rules gamma0betaModes.m412.bad := by
  have tmp : Covers (packedStencil 2 412).kinds (packedStencil 2 412).rules GammaIrreducible3Expanded.m412.bad := by
    rw [←GammaIrreducible3Expansion.expand412]
    change Covers (packedStencil 2 412).kinds (packedStencil 2 412).rules (signedOrbit (packedStencil 2 412).kinds GammaIrreducible3Modes.m412.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible3Modes.m412) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible3Book.complete412
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_416 : Covers (packedStencil 2 416).kinds (packedStencil 2 416).rules gamma0betaModes.m416.bad := by
  have tmp : Covers (packedStencil 2 416).kinds (packedStencil 2 416).rules GammaIrreducible3Expanded.m416.bad := by
    rw [←GammaIrreducible3Expansion.expand416]
    change Covers (packedStencil 2 416).kinds (packedStencil 2 416).rules (signedOrbit (packedStencil 2 416).kinds GammaIrreducible3Modes.m416.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible3Modes.m416) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible3Book.complete416
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 2 9 0x12264).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
