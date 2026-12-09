module

public import Draft.Core.GateRowsData.K4GammaFork
public import Draft.Core.GateSparseChart
public import Draft.Core.GateRowsData.SparseK4Plan0
public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Compact0Level0Part0
public import Draft.Core.GateRowsData.Compact0Level0Part1
public import Draft.Core.GateRowsData.Compact0Level0Part2
public import Draft.Core.GateRowsData.Compact0Level0Part3
public import Draft.Core.GateRowsData.Compact0Level0Part4
public import Draft.Core.GateSinglePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.K4CompactBank2

open GateBits GateTable

theorem row578 : (packedStencil 0 578).NamedBank := by
  have cert := CompactRows.cover0_578
  exact Stencil.NamedBank.empty cert

theorem row605 : (packedStencil 0 605).NamedBank := by
  have cert := CompactRows.cover0_605
  exact Stencil.NamedBank.empty cert

theorem row389 : (packedStencil 0 389).NamedBank := by
  have cert := CompactRows.cover0_389
  exact Stencil.NamedBank.empty cert

theorem row572 : (packedStencil 0 572).NamedBank := by
  have cert := CompactRows.cover0_572
  exact Stencil.NamedBank.empty cert

theorem row599 : (packedStencil 0 599).NamedBank := by
  have cert := CompactRows.cover0_599
  exact Stencil.NamedBank.empty cert

theorem row383 : (packedStencil 0 383).NamedBank := by
  have cert := CompactRows.cover0_383
  exact Stencil.NamedBank.empty cert

theorem row500 : (packedStencil 0 500).NamedBank := by
  have cert := CompactRows.cover0_500
  exact Stencil.NamedBank.empty cert

theorem row419 : (packedStencil 0 419).NamedBank := by
  have cert := CompactRows.cover0_419
  exact Stencil.NamedBank.empty cert

theorem row527 : (packedStencil 0 527).NamedBank := K4GammaFork.tetrahedron

theorem row203 : (packedStencil 0 203).NamedBank := by
  have cert := CompactRows.cover0_203
  exact Stencil.NamedBank.empty cert

theorem row446 : (packedStencil 0 446).NamedBank := by
  have cert := CompactRows.cover0_446
  have equal : K4Modes.m446.bad = SparseK4Plan0.bad446 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert SparseK4Plan0.codes446 SparseK4Plan0.d446
    (by decide +kernel) (by decide +kernel) SparseK4Plan0.ok446

theorem row311 : (packedStencil 0 311).NamedBank := by
  have cert := CompactRows.cover0_311
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [578,605,389,572,599,383,500,419,527,203,446,311]

theorem covered : ∀ w ∈ codes, (packedStencil 0 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row578
  · exact row605
  · exact row389
  · exact row572
  · exact row599
  · exact row383
  · exact row500
  · exact row419
  · exact row527
  · exact row203
  · exact row446
  · exact row311

end Seven.GateCore.K4CompactBank2
