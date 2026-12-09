module

public import Draft.Core.GateSparseChart
public import Draft.Core.GateRowsData.SparseK4Plan0
public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Compact0Level0Part0
public import Draft.Core.GateRowsData.Compact0Level0Part1
public import Draft.Core.GateRowsData.Compact0Level0Part2
public import Draft.Core.GateSinglePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.K4CompactBank3

open GateBits GateTable

theorem row347 : (packedStencil 0 347).NamedBank := by
  have cert := CompactRows.cover0_347
  exact Stencil.NamedBank.empty cert

theorem row131 : (packedStencil 0 131).NamedBank := by
  have cert := CompactRows.cover0_131
  exact Stencil.NamedBank.empty cert

theorem row374 : (packedStencil 0 374).NamedBank := by
  have cert := CompactRows.cover0_374
  have equal : K4Modes.m374.bad = SparseK4Plan0.bad374 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert SparseK4Plan0.codes374 SparseK4Plan0.d374
    (by decide +kernel) (by decide +kernel) SparseK4Plan0.ok374

theorem row341 : (packedStencil 0 341).NamedBank := by
  have cert := CompactRows.cover0_341
  exact Stencil.NamedBank.empty cert

theorem row125 : (packedStencil 0 125).NamedBank := by
  have cert := CompactRows.cover0_125
  exact Stencil.NamedBank.empty cert

theorem row368 : (packedStencil 0 368).NamedBank := by
  have cert := CompactRows.cover0_368
  have equal : K4Modes.m368.bad = SparseK4Plan0.bad368 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert SparseK4Plan0.codes368 SparseK4Plan0.d368
    (by decide +kernel) (by decide +kernel) SparseK4Plan0.ok368

def codes : List ℕ := [347,131,374,341,125,368]

theorem covered : ∀ w ∈ codes, (packedStencil 0 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact row347
  · exact row131
  · exact row374
  · exact row341
  · exact row125
  · exact row368

end Seven.GateCore.K4CompactBank3
