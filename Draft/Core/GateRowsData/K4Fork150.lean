module

public import Draft.Core.GateOrbitSupply
public import Draft.Core.GateStrategies

@[expose] public section

/-! # A full four-site fork gate with two paired runs -/

namespace Seven.GateCore.CompactExamples
open GateBits GateTable
set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def tetra : ModeRow := ⟨150,0,[]⟩

private def physicalWitness : Chunk := ⟨0,
      wordBlock 12 42 0x38654578e8c3ae3d5532344e695895a4ed233344696516b289aa59b0cca2d2c67268e791a63accb19cacd15d623204486917b2890a4cad9d22d6c64eb23c95⟩

private theorem witnessed : tetra.Ranked models[0]! #[0] 0 1 :=
  ModeRow.Ranked.leaf (j:=0) (ids:=#[0]) physicalWitness (by decide +kernel) (by decide +kernel)

theorem tetra_fork : (packedStencil 0 150).NamedBank := by
  apply Stencil.NamedBank.empty
  apply ModeRow.orbit_covers (m:=models[0]!) (row:=tetra) (pre:=[]) (ids:=#[0])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact witnessed

end Seven.GateCore.CompactExamples
