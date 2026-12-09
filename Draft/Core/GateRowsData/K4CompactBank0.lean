module

public import Draft.Core.GateRowsData.K4Fork150
public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Compact0Level0Part0
public import Draft.Core.GateRowsData.Compact0Level0Part4
public import Draft.Core.GateRowsData.Compact0Level0Part5
public import Draft.Core.GateRowsData.Compact0Level1Part0
public import Draft.Core.GateSinglePlan

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.K4CompactBank0

open GateBits GateTable

theorem row687 : (packedStencil 0 687).NamedBank := by
  have cert := CompactRows.cover0_687
  exact Stencil.NamedBank.empty cert

theorem row228 : (packedStencil 0 228).NamedBank := by
  have cert := CompactRows.cover0_228
  exact Stencil.NamedBank.empty cert

theorem row471 : (packedStencil 0 471).NamedBank := by
  have cert := CompactRows.cover0_471
  exact Stencil.NamedBank.empty cert

theorem row615 : (packedStencil 0 615).NamedBank := by
  have cert := CompactRows.cover0_615
  exact Stencil.NamedBank.empty cert

theorem row156 : (packedStencil 0 156).NamedBank := by
  have cert := CompactRows.cover0_156
  exact Stencil.NamedBank.empty cert

theorem row399 : (packedStencil 0 399).NamedBank := by
  have cert := CompactRows.cover0_399
  exact Stencil.NamedBank.empty cert

theorem row609 : (packedStencil 0 609).NamedBank := by
  have cert := CompactRows.cover0_609
  exact Stencil.NamedBank.empty cert

theorem row150 : (packedStencil 0 150).NamedBank := CompactExamples.tetra_fork

theorem row393 : (packedStencil 0 393).NamedBank := by
  have cert := CompactRows.cover0_393
  exact Stencil.NamedBank.empty cert

theorem row631 : (packedStencil 0 631).NamedBank := by
  have cert := CompactRows.cover0_631
  exact Stencil.NamedBank.empty cert

theorem row625 : (packedStencil 0 625).NamedBank := by
  have cert := CompactRows.cover0_625
  exact Stencil.NamedBank.empty cert

theorem row661 : (packedStencil 0 661).NamedBank := by
  have cert := CompactRows.cover0_661
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [687,228,471,615,156,399,609,150,393,631,625,661]

theorem covered : ∀ w ∈ codes, (packedStencil 0 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row687
  · exact row228
  · exact row471
  · exact row615
  · exact row156
  · exact row399
  · exact row609
  · exact row150
  · exact row393
  · exact row631
  · exact row625
  · exact row661

end Seven.GateCore.K4CompactBank0
