module

public import Draft.Core.GateOrbitSupply
public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.GammaIrreducible3Book
public import Draft.Core.GateRowsData.GammaIrreducible3Expansion
public import Draft.Core.GateRowsData.GammaIrreducible4Book
public import Draft.Core.GateRowsData.GammaIrreducible4Expansion
public import Draft.Core.GateRowsData.GammaPrefixChecks
public import Draft.Core.GateRowsData.gamma0betaModes
public import Draft.Core.GateSuppressedTable

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover2_418 : Covers (packedStencil 2 418).kinds (packedStencil 2 418).rules gamma0betaModes.m418.bad := by
  have tmp : Covers (packedStencil 2 418).kinds (packedStencil 2 418).rules GammaIrreducible3Expanded.m418.bad := by
    rw [←GammaIrreducible3Expansion.expand418]
    change Covers (packedStencil 2 418).kinds (packedStencil 2 418).rules (signedOrbit (packedStencil 2 418).kinds GammaIrreducible3Modes.m418.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible3Modes.m418) (pre:=[.tip,.mark]) (ids:=GammaPrefixes.p31)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p31_complete
    · exact GammaIrreducible3Book.complete418
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_420 : Covers (packedStencil 2 420).kinds (packedStencil 2 420).rules gamma0betaModes.m420.bad := by
  have tmp : Covers (packedStencil 2 420).kinds (packedStencil 2 420).rules GammaIrreducible3Expanded.m420.bad := by
    rw [←GammaIrreducible3Expansion.expand420]
    change Covers (packedStencil 2 420).kinds (packedStencil 2 420).rules (signedOrbit (packedStencil 2 420).kinds GammaIrreducible3Modes.m420.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible3Modes.m420) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible3Book.complete420
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_424 : Covers (packedStencil 2 424).kinds (packedStencil 2 424).rules gamma0betaModes.m424.bad := by
  have tmp : Covers (packedStencil 2 424).kinds (packedStencil 2 424).rules GammaIrreducible3Expanded.m424.bad := by
    rw [←GammaIrreducible3Expansion.expand424]
    change Covers (packedStencil 2 424).kinds (packedStencil 2 424).rules (signedOrbit (packedStencil 2 424).kinds GammaIrreducible3Modes.m424.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible3Modes.m424) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible3Book.complete424
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_426 : Covers (packedStencil 2 426).kinds (packedStencil 2 426).rules gamma0betaModes.m426.bad := by
  have tmp : Covers (packedStencil 2 426).kinds (packedStencil 2 426).rules GammaIrreducible3Expanded.m426.bad := by
    rw [←GammaIrreducible3Expansion.expand426]
    change Covers (packedStencil 2 426).kinds (packedStencil 2 426).rules (signedOrbit (packedStencil 2 426).kinds GammaIrreducible3Modes.m426.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible3Modes.m426) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible3Book.complete426
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_434 : Covers (packedStencil 2 434).kinds (packedStencil 2 434).rules gamma0betaModes.m434.bad := by
  have tmp : Covers (packedStencil 2 434).kinds (packedStencil 2 434).rules GammaIrreducible4Expanded.m434.bad := by
    rw [←GammaIrreducible4Expansion.expand434]
    change Covers (packedStencil 2 434).kinds (packedStencil 2 434).rules (signedOrbit (packedStencil 2 434).kinds GammaIrreducible4Modes.m434.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible4Modes.m434) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible4Book.complete434
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_436 : Covers (packedStencil 2 436).kinds (packedStencil 2 436).rules gamma0betaModes.m436.bad := by
  have tmp : Covers (packedStencil 2 436).kinds (packedStencil 2 436).rules GammaIrreducible4Expanded.m436.bad := by
    rw [←GammaIrreducible4Expansion.expand436]
    change Covers (packedStencil 2 436).kinds (packedStencil 2 436).rules (signedOrbit (packedStencil 2 436).kinds GammaIrreducible4Modes.m436.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible4Modes.m436) (pre:=[.tip,.mark]) (ids:=GammaPrefixes.p31)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p31_complete
    · exact GammaIrreducible4Book.complete436
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_438 : Covers (packedStencil 2 438).kinds (packedStencil 2 438).rules gamma0betaModes.m438.bad := by
  have tmp : Covers (packedStencil 2 438).kinds (packedStencil 2 438).rules GammaIrreducible4Expanded.m438.bad := by
    rw [←GammaIrreducible4Expansion.expand438]
    change Covers (packedStencil 2 438).kinds (packedStencil 2 438).rules (signedOrbit (packedStencil 2 438).kinds GammaIrreducible4Modes.m438.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible4Modes.m438) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible4Book.complete438
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_442 : Covers (packedStencil 2 442).kinds (packedStencil 2 442).rules gamma0betaModes.m442.bad := by
  have tmp : Covers (packedStencil 2 442).kinds (packedStencil 2 442).rules GammaIrreducible4Expanded.m442.bad := by
    rw [←GammaIrreducible4Expansion.expand442]
    change Covers (packedStencil 2 442).kinds (packedStencil 2 442).rules (signedOrbit (packedStencil 2 442).kinds GammaIrreducible4Modes.m442.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible4Modes.m442) (pre:=[.tip,.mark]) (ids:=GammaPrefixes.p31)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p31_complete
    · exact GammaIrreducible4Book.complete442
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_444 : Covers (packedStencil 2 444).kinds (packedStencil 2 444).rules gamma0betaModes.m444.bad := by
  have tmp : Covers (packedStencil 2 444).kinds (packedStencil 2 444).rules GammaIrreducible4Expanded.m444.bad := by
    rw [←GammaIrreducible4Expansion.expand444]
    change Covers (packedStencil 2 444).kinds (packedStencil 2 444).rules (signedOrbit (packedStencil 2 444).kinds GammaIrreducible4Modes.m444.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible4Modes.m444) (pre:=[.tip,.mark]) (ids:=GammaPrefixes.p31)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p31_complete
    · exact GammaIrreducible4Book.complete444
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_450 : Covers (packedStencil 2 450).kinds (packedStencil 2 450).rules gamma0betaModes.m450.bad := by
  have tmp : Covers (packedStencil 2 450).kinds (packedStencil 2 450).rules GammaIrreducible4Expanded.m450.bad := by
    rw [←GammaIrreducible4Expansion.expand450]
    change Covers (packedStencil 2 450).kinds (packedStencil 2 450).rules (signedOrbit (packedStencil 2 450).kinds GammaIrreducible4Modes.m450.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible4Modes.m450) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible4Book.complete450
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_460 : Covers (packedStencil 2 460).kinds (packedStencil 2 460).rules gamma0betaModes.m460.bad := by
  have tmp : Covers (packedStencil 2 460).kinds (packedStencil 2 460).rules GammaIrreducible4Expanded.m460.bad := by
    rw [←GammaIrreducible4Expansion.expand460]
    change Covers (packedStencil 2 460).kinds (packedStencil 2 460).rules (signedOrbit (packedStencil 2 460).kinds GammaIrreducible4Modes.m460.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible4Modes.m460) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible4Book.complete460
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_462 : Covers (packedStencil 2 462).kinds (packedStencil 2 462).rules gamma0betaModes.m462.bad := by
  have tmp : Covers (packedStencil 2 462).kinds (packedStencil 2 462).rules GammaIrreducible4Expanded.m462.bad := by
    rw [←GammaIrreducible4Expansion.expand462]
    change Covers (packedStencil 2 462).kinds (packedStencil 2 462).rules (signedOrbit (packedStencil 2 462).kinds GammaIrreducible4Modes.m462.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible4Modes.m462) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible4Book.complete462
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
