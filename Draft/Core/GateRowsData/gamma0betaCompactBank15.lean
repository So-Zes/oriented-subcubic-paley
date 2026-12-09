module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Compact2Level0Part0
public import Draft.Core.GateRowsData.Compact2Level0Part1
public import Draft.Core.GateRowsData.Compact2Level1Part0
public import Draft.Core.GateRowsData.Compact2Level1Part3
public import Draft.Core.GateRowsData.Compact2Level1Part4
public import Draft.Core.GateSinglePlan

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.gamma0betaCompactBank15

open GateBits GateTable

theorem row68 : (packedStencil 2 68).NamedBank := by
  have cert := CompactRows.cover2_68
  exact Stencil.NamedBank.empty cert

theorem row104 : (packedStencil 2 104).NamedBank := by
  have cert := CompactRows.cover2_104
  exact Stencil.NamedBank.empty cert

theorem row50 : (packedStencil 2 50).NamedBank := by
  have cert := CompactRows.cover2_50
  exact Stencil.NamedBank.empty cert

theorem row818 : (packedStencil 2 818).NamedBank := by
  have cert := CompactRows.cover2_818
  exact Stencil.NamedBank.empty cert

theorem row332 : (packedStencil 2 332).NamedBank := by
  have cert := CompactRows.cover2_332
  exact Stencil.NamedBank.empty cert

theorem row764 : (packedStencil 2 764).NamedBank := by
  have cert := CompactRows.cover2_764
  exact Stencil.NamedBank.empty cert

theorem row278 : (packedStencil 2 278).NamedBank := by
  have cert := CompactRows.cover2_278
  exact Stencil.NamedBank.empty cert

theorem row116 : (packedStencil 2 116).NamedBank := by
  have cert := CompactRows.cover2_116
  exact Stencil.NamedBank.empty cert

theorem row746 : (packedStencil 2 746).NamedBank := by
  have cert := CompactRows.cover2_746
  exact Stencil.NamedBank.empty cert

theorem row260 : (packedStencil 2 260).NamedBank := by
  have cert := CompactRows.cover2_260
  exact Stencil.NamedBank.empty cert

theorem row98 : (packedStencil 2 98).NamedBank := by
  have cert := CompactRows.cover2_98
  exact Stencil.NamedBank.empty cert

theorem row44 : (packedStencil 2 44).NamedBank := by
  have cert := CompactRows.cover2_44
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [68,104,50,818,332,764,278,116,746,260,98,44]

theorem covered : ∀ w ∈ codes, (packedStencil 2 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row68
  · exact row104
  · exact row50
  · exact row818
  · exact row332
  · exact row764
  · exact row278
  · exact row116
  · exact row746
  · exact row260
  · exact row98
  · exact row44

end Seven.GateCore.gamma0betaCompactBank15
