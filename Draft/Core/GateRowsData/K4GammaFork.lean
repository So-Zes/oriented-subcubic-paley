module

public import Draft.Core.GateOrbitSupply
public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.K4Fork527Prefixes
public import Draft.Core.GateStrategies
public import Draft.Core.GateSuppressedTable

@[expose] public section

/-! # Two unconditional four-contact gates joined by suppressing a directed tip -/

namespace Seven.GateCore.K4GammaFork

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem tetrahedron_cover : Covers (packedStencil 0 527).kinds (packedStencil 0 527).rules [] := by
  apply ModeRow.orbit_covers (m:=models[0]!) (row:=Fork527.mode) (pre:=[.run]) (ids:=Fork527.prefixes)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Fork527.span

theorem tetrahedron : (packedStencil 0 527).NamedBank := Stencil.NamedBank.empty tetrahedron_cover

private def tip : Suppression :=
  ⟨0,4,1,0,⟨[2,1,0,3,0],[3,1,0,4,2],[2,1,4,0,3]⟩⟩

theorem gamma_cover : Covers (packedStencil 2 106).kinds (packedStencil 2 106).rules [] := by
  apply tip.covers (src:=(packedStencil 0 527).rules) (ks:=(packedStencil 0 527).kinds)
    (by decide +kernel) tetrahedron_cover
  intro w hw
  exact (List.not_mem_nil hw).elim

theorem gamma : (packedStencil 2 106).NamedBank := Stencil.NamedBank.empty gamma_cover

end Seven.GateCore.K4GammaFork
