module

public import Draft.Core.GateOrbitSupply
public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.GammaIrreducible4Book
public import Draft.Core.GateRowsData.GammaIrreducible4Expansion
public import Draft.Core.GateRowsData.GammaIrreducible5Book
public import Draft.Core.GateRowsData.GammaIrreducible5Expansion
public import Draft.Core.GateRowsData.GammaPrefixChecks
public import Draft.Core.GateRowsData.gamma0betaModes
public import Draft.Core.GateSuppressedTable

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover2_468 : Covers (packedStencil 2 468).kinds (packedStencil 2 468).rules gamma0betaModes.m468.bad := by
  have tmp : Covers (packedStencil 2 468).kinds (packedStencil 2 468).rules GammaIrreducible4Expanded.m468.bad := by
    rw [←GammaIrreducible4Expansion.expand468]
    change Covers (packedStencil 2 468).kinds (packedStencil 2 468).rules (signedOrbit (packedStencil 2 468).kinds GammaIrreducible4Modes.m468.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible4Modes.m468) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible4Book.complete468
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_572 : Covers (packedStencil 2 572).kinds (packedStencil 2 572).rules gamma0betaModes.m572.bad := by
  have tmp : Covers (packedStencil 2 572).kinds (packedStencil 2 572).rules GammaIrreducible4Expanded.m572.bad := by
    rw [←GammaIrreducible4Expansion.expand572]
    change Covers (packedStencil 2 572).kinds (packedStencil 2 572).rules (signedOrbit (packedStencil 2 572).kinds GammaIrreducible4Modes.m572.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible4Modes.m572) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible4Book.complete572
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_574 : Covers (packedStencil 2 574).kinds (packedStencil 2 574).rules gamma0betaModes.m574.bad := by
  have tmp : Covers (packedStencil 2 574).kinds (packedStencil 2 574).rules GammaIrreducible5Expanded.m574.bad := by
    rw [←GammaIrreducible5Expansion.expand574]
    change Covers (packedStencil 2 574).kinds (packedStencil 2 574).rules (signedOrbit (packedStencil 2 574).kinds GammaIrreducible5Modes.m574.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible5Modes.m574) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible5Book.complete574
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_580 : Covers (packedStencil 2 580).kinds (packedStencil 2 580).rules gamma0betaModes.m580.bad := by
  have tmp : Covers (packedStencil 2 580).kinds (packedStencil 2 580).rules GammaIrreducible5Expanded.m580.bad := by
    rw [←GammaIrreducible5Expansion.expand580]
    change Covers (packedStencil 2 580).kinds (packedStencil 2 580).rules (signedOrbit (packedStencil 2 580).kinds GammaIrreducible5Modes.m580.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible5Modes.m580) (pre:=[.tip,.mark]) (ids:=GammaPrefixes.p31)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p31_complete
    · exact GammaIrreducible5Book.complete580
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_582 : Covers (packedStencil 2 582).kinds (packedStencil 2 582).rules gamma0betaModes.m582.bad := by
  have tmp : Covers (packedStencil 2 582).kinds (packedStencil 2 582).rules GammaIrreducible5Expanded.m582.bad := by
    rw [←GammaIrreducible5Expansion.expand582]
    change Covers (packedStencil 2 582).kinds (packedStencil 2 582).rules (signedOrbit (packedStencil 2 582).kinds GammaIrreducible5Modes.m582.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible5Modes.m582) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible5Book.complete582
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_588 : Covers (packedStencil 2 588).kinds (packedStencil 2 588).rules gamma0betaModes.m588.bad := by
  have tmp : Covers (packedStencil 2 588).kinds (packedStencil 2 588).rules GammaIrreducible5Expanded.m588.bad := by
    rw [←GammaIrreducible5Expansion.expand588]
    change Covers (packedStencil 2 588).kinds (packedStencil 2 588).rules (signedOrbit (packedStencil 2 588).kinds GammaIrreducible5Modes.m588.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible5Modes.m588) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible5Book.complete588
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_596 : Covers (packedStencil 2 596).kinds (packedStencil 2 596).rules gamma0betaModes.m596.bad := by
  have tmp : Covers (packedStencil 2 596).kinds (packedStencil 2 596).rules GammaIrreducible5Expanded.m596.bad := by
    rw [←GammaIrreducible5Expansion.expand596]
    change Covers (packedStencil 2 596).kinds (packedStencil 2 596).rules (signedOrbit (packedStencil 2 596).kinds GammaIrreducible5Modes.m596.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible5Modes.m596) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible5Book.complete596
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_598 : Covers (packedStencil 2 598).kinds (packedStencil 2 598).rules gamma0betaModes.m598.bad := by
  have tmp : Covers (packedStencil 2 598).kinds (packedStencil 2 598).rules GammaIrreducible5Expanded.m598.bad := by
    rw [←GammaIrreducible5Expansion.expand598]
    change Covers (packedStencil 2 598).kinds (packedStencil 2 598).rules (signedOrbit (packedStencil 2 598).kinds GammaIrreducible5Modes.m598.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible5Modes.m598) (pre:=[.tip,.mark]) (ids:=GammaPrefixes.p31)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p31_complete
    · exact GammaIrreducible5Book.complete598
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_604 : Covers (packedStencil 2 604).kinds (packedStencil 2 604).rules gamma0betaModes.m604.bad := by
  have tmp : Covers (packedStencil 2 604).kinds (packedStencil 2 604).rules GammaIrreducible5Expanded.m604.bad := by
    rw [←GammaIrreducible5Expansion.expand604]
    change Covers (packedStencil 2 604).kinds (packedStencil 2 604).rules (signedOrbit (packedStencil 2 604).kinds GammaIrreducible5Modes.m604.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible5Modes.m604) (pre:=[.tip,.mark]) (ids:=GammaPrefixes.p31)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p31_complete
    · exact GammaIrreducible5Book.complete604
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 5 18 0x14b4a0e68c1ee6b0a418820).toArray) (by decide +kernel) w hw

theorem cover2_606 : Covers (packedStencil 2 606).kinds (packedStencil 2 606).rules gamma0betaModes.m606.bad := by
  have tmp : Covers (packedStencil 2 606).kinds (packedStencil 2 606).rules GammaIrreducible5Expanded.m606.bad := by
    rw [←GammaIrreducible5Expansion.expand606]
    change Covers (packedStencil 2 606).kinds (packedStencil 2 606).rules (signedOrbit (packedStencil 2 606).kinds GammaIrreducible5Modes.m606.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible5Modes.m606) (pre:=[.tip,.mark]) (ids:=GammaPrefixes.p31)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p31_complete
    · exact GammaIrreducible5Book.complete606
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_612 : Covers (packedStencil 2 612).kinds (packedStencil 2 612).rules gamma0betaModes.m612.bad := by
  have tmp : Covers (packedStencil 2 612).kinds (packedStencil 2 612).rules GammaIrreducible5Expanded.m612.bad := by
    rw [←GammaIrreducible5Expansion.expand612]
    change Covers (packedStencil 2 612).kinds (packedStencil 2 612).rules (signedOrbit (packedStencil 2 612).kinds GammaIrreducible5Modes.m612.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible5Modes.m612) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible5Book.complete612
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_622 : Covers (packedStencil 2 622).kinds (packedStencil 2 622).rules gamma0betaModes.m622.bad := by
  have tmp : Covers (packedStencil 2 622).kinds (packedStencil 2 622).rules GammaIrreducible5Expanded.m622.bad := by
    rw [←GammaIrreducible5Expansion.expand622]
    change Covers (packedStencil 2 622).kinds (packedStencil 2 622).rules (signedOrbit (packedStencil 2 622).kinds GammaIrreducible5Modes.m622.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible5Modes.m622) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible5Book.complete622
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
