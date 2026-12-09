module

public import Draft.Core.GateOrbitSupply
public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.GammaIrreducible0Book
public import Draft.Core.GateRowsData.GammaIrreducible0Expansion
public import Draft.Core.GateRowsData.GammaIrreducible1Book
public import Draft.Core.GateRowsData.GammaIrreducible1Expansion
public import Draft.Core.GateRowsData.GammaPrefixChecks
public import Draft.Core.GateRowsData.gamma0betaModes
public import Draft.Core.GateSuppressedTable

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover2_260 : Covers (packedStencil 2 260).kinds (packedStencil 2 260).rules gamma0betaModes.m260.bad := by
  have tmp : Covers (packedStencil 2 260).kinds (packedStencil 2 260).rules GammaIrreducible0Expanded.m260.bad := by
    rw [←GammaIrreducible0Expansion.expand260]
    change Covers (packedStencil 2 260).kinds (packedStencil 2 260).rules (signedOrbit (packedStencil 2 260).kinds GammaIrreducible0Modes.m260.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible0Modes.m260) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible0Book.complete260
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_268 : Covers (packedStencil 2 268).kinds (packedStencil 2 268).rules gamma0betaModes.m268.bad := by
  have tmp : Covers (packedStencil 2 268).kinds (packedStencil 2 268).rules GammaIrreducible0Expanded.m268.bad := by
    rw [←GammaIrreducible0Expansion.expand268]
    change Covers (packedStencil 2 268).kinds (packedStencil 2 268).rules (signedOrbit (packedStencil 2 268).kinds GammaIrreducible0Modes.m268.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible0Modes.m268) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible0Book.complete268
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_278 : Covers (packedStencil 2 278).kinds (packedStencil 2 278).rules gamma0betaModes.m278.bad := by
  have tmp : Covers (packedStencil 2 278).kinds (packedStencil 2 278).rules GammaIrreducible0Expanded.m278.bad := by
    rw [←GammaIrreducible0Expansion.expand278]
    change Covers (packedStencil 2 278).kinds (packedStencil 2 278).rules (signedOrbit (packedStencil 2 278).kinds GammaIrreducible0Modes.m278.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible0Modes.m278) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible0Book.complete278
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_284 : Covers (packedStencil 2 284).kinds (packedStencil 2 284).rules gamma0betaModes.m284.bad := by
  have tmp : Covers (packedStencil 2 284).kinds (packedStencil 2 284).rules GammaIrreducible0Expanded.m284.bad := by
    rw [←GammaIrreducible0Expansion.expand284]
    change Covers (packedStencil 2 284).kinds (packedStencil 2 284).rules (signedOrbit (packedStencil 2 284).kinds GammaIrreducible0Modes.m284.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible0Modes.m284) (pre:=[.tip,.run]) (ids:=GammaPrefixes.p32)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p32_complete
    · exact GammaIrreducible0Book.complete284
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 3 6 0x13948).toArray) (by decide +kernel) w hw

theorem cover2_286 : Covers (packedStencil 2 286).kinds (packedStencil 2 286).rules gamma0betaModes.m286.bad := by
  have tmp : Covers (packedStencil 2 286).kinds (packedStencil 2 286).rules GammaIrreducible0Expanded.m286.bad := by
    rw [←GammaIrreducible0Expansion.expand286]
    change Covers (packedStencil 2 286).kinds (packedStencil 2 286).rules (signedOrbit (packedStencil 2 286).kinds GammaIrreducible0Modes.m286.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible0Modes.m286) (pre:=[.tip,.mark]) (ids:=GammaPrefixes.p31)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p31_complete
    · exact GammaIrreducible0Book.complete286
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 6 60 0x44f4196985d559350c2c8289a6689e7555944d148f41a65760e3451039e385c6da6585d65544d24503c7182040 ++
      wordBlock 6 6 0xa259207d2).toArray) (by decide +kernel) w hw

theorem cover2_292 : Covers (packedStencil 2 292).kinds (packedStencil 2 292).rules gamma0betaModes.m292.bad := by
  have tmp : Covers (packedStencil 2 292).kinds (packedStencil 2 292).rules GammaIrreducible0Expanded.m292.bad := by
    rw [←GammaIrreducible0Expansion.expand292]
    change Covers (packedStencil 2 292).kinds (packedStencil 2 292).rules (signedOrbit (packedStencil 2 292).kinds GammaIrreducible0Modes.m292.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible0Modes.m292) (pre:=[.tip,.mark]) (ids:=GammaPrefixes.p31)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p31_complete
    · exact GammaIrreducible0Book.complete292
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 4 9 0x854723610).toArray) (by decide +kernel) w hw

theorem cover2_294 : Covers (packedStencil 2 294).kinds (packedStencil 2 294).rules gamma0betaModes.m294.bad := by
  have tmp : Covers (packedStencil 2 294).kinds (packedStencil 2 294).rules GammaIrreducible0Expanded.m294.bad := by
    rw [←GammaIrreducible0Expansion.expand294]
    change Covers (packedStencil 2 294).kinds (packedStencil 2 294).rules (signedOrbit (packedStencil 2 294).kinds GammaIrreducible0Modes.m294.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible0Modes.m294) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible0Book.complete294
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_302 : Covers (packedStencil 2 302).kinds (packedStencil 2 302).rules gamma0betaModes.m302.bad := by
  have tmp : Covers (packedStencil 2 302).kinds (packedStencil 2 302).rules GammaIrreducible0Expanded.m302.bad := by
    rw [←GammaIrreducible0Expansion.expand302]
    change Covers (packedStencil 2 302).kinds (packedStencil 2 302).rules (signedOrbit (packedStencil 2 302).kinds GammaIrreducible0Modes.m302.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible0Modes.m302) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible0Book.complete302
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_308 : Covers (packedStencil 2 308).kinds (packedStencil 2 308).rules gamma0betaModes.m308.bad := by
  have tmp : Covers (packedStencil 2 308).kinds (packedStencil 2 308).rules GammaIrreducible0Expanded.m308.bad := by
    rw [←GammaIrreducible0Expansion.expand308]
    change Covers (packedStencil 2 308).kinds (packedStencil 2 308).rules (signedOrbit (packedStencil 2 308).kinds GammaIrreducible0Modes.m308.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible0Modes.m308) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible0Book.complete308
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_310 : Covers (packedStencil 2 310).kinds (packedStencil 2 310).rules gamma0betaModes.m310.bad := by
  have tmp : Covers (packedStencil 2 310).kinds (packedStencil 2 310).rules GammaIrreducible0Expanded.m310.bad := by
    rw [←GammaIrreducible0Expansion.expand310]
    change Covers (packedStencil 2 310).kinds (packedStencil 2 310).rules (signedOrbit (packedStencil 2 310).kinds GammaIrreducible0Modes.m310.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible0Modes.m310) (pre:=[.tip,.mark]) (ids:=GammaPrefixes.p31)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p31_complete
    · exact GammaIrreducible0Book.complete310
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 4 15 0xda954eb732c8610).toArray) (by decide +kernel) w hw

theorem cover2_316 : Covers (packedStencil 2 316).kinds (packedStencil 2 316).rules gamma0betaModes.m316.bad := by
  have tmp : Covers (packedStencil 2 316).kinds (packedStencil 2 316).rules GammaIrreducible1Expanded.m316.bad := by
    rw [←GammaIrreducible1Expansion.expand316]
    change Covers (packedStencil 2 316).kinds (packedStencil 2 316).rules (signedOrbit (packedStencil 2 316).kinds GammaIrreducible1Modes.m316.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible1Modes.m316) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible1Book.complete316
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_318 : Covers (packedStencil 2 318).kinds (packedStencil 2 318).rules gamma0betaModes.m318.bad := by
  have tmp : Covers (packedStencil 2 318).kinds (packedStencil 2 318).rules GammaIrreducible1Expanded.m318.bad := by
    rw [←GammaIrreducible1Expansion.expand318]
    change Covers (packedStencil 2 318).kinds (packedStencil 2 318).rules (signedOrbit (packedStencil 2 318).kinds GammaIrreducible1Modes.m318.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible1Modes.m318) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible1Book.complete318
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
