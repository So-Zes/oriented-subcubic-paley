module

public import Draft.Core.GateSparseChart
public import Draft.Core.GateRowsData.SparseK4Plan0
public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Compact0Level0Part0
public import Draft.Core.GateRowsData.Compact0Level0Part2
public import Draft.Core.GateRowsData.Compact0Level0Part3
public import Draft.Core.GateRowsData.Compact0Level0Part4
public import Draft.Core.GateRowsData.Compact0Level0Part5
public import Draft.Core.GateRowsData.Compact0Level1Part0
public import Draft.Core.GateSinglePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.K4CompactBank1

open GateBits GateTable

theorem row688 : (packedStencil 0 688).NamedBank := by
  have cert := CompactRows.cover0_688
  have equal : K4Modes.m688.bad = SparseK4Plan0.bad688 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert SparseK4Plan0.codes688 SparseK4Plan0.d688
    (by decide +kernel) (by decide +kernel) SparseK4Plan0.ok688

theorem row553 : (packedStencil 0 553).NamedBank := by
  have cert := CompactRows.cover0_553
  exact Stencil.NamedBank.empty cert

theorem row229 : (packedStencil 0 229).NamedBank := by
  have cert := CompactRows.cover0_229
  exact Stencil.NamedBank.empty cert

theorem row472 : (packedStencil 0 472).NamedBank := by
  have cert := CompactRows.cover0_472
  have equal : K4Modes.m472.bad = SparseK4Plan0.bad472 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert SparseK4Plan0.codes472 SparseK4Plan0.d472
    (by decide +kernel) (by decide +kernel) SparseK4Plan0.ok472

theorem row589 : (packedStencil 0 589).NamedBank := by
  have cert := CompactRows.cover0_589
  exact Stencil.NamedBank.empty cert

theorem row616 : (packedStencil 0 616).NamedBank := by
  have cert := CompactRows.cover0_616
  have equal : K4Modes.m616.bad = SparseK4Plan0.bad616 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert SparseK4Plan0.codes616 SparseK4Plan0.d616
    (by decide +kernel) (by decide +kernel) SparseK4Plan0.ok616

theorem row157 : (packedStencil 0 157).NamedBank := by
  have cert := CompactRows.cover0_157
  exact Stencil.NamedBank.empty cert

theorem row400 : (packedStencil 0 400).NamedBank := by
  have cert := CompactRows.cover0_400
  exact Stencil.NamedBank.empty cert

theorem row583 : (packedStencil 0 583).NamedBank := by
  have cert := CompactRows.cover0_583
  exact Stencil.NamedBank.empty cert

theorem row610 : (packedStencil 0 610).NamedBank := by
  have cert := CompactRows.cover0_610
  have equal : K4Modes.m610.bad = SparseK4Plan0.bad610 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert SparseK4Plan0.codes610 SparseK4Plan0.d610
    (by decide +kernel) (by decide +kernel) SparseK4Plan0.ok610

theorem row151 : (packedStencil 0 151).NamedBank := by
  have cert := CompactRows.cover0_151
  exact Stencil.NamedBank.empty cert

theorem row394 : (packedStencil 0 394).NamedBank := by
  have cert := CompactRows.cover0_394
  have equal : K4Modes.m394.bad = SparseK4Plan0.bad394 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert SparseK4Plan0.codes394 SparseK4Plan0.d394
    (by decide +kernel) (by decide +kernel) SparseK4Plan0.ok394

def codes : List ℕ := [688,553,229,472,589,616,157,400,583,610,151,394]

theorem covered : ∀ w ∈ codes, (packedStencil 0 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row688
  · exact row553
  · exact row229
  · exact row472
  · exact row589
  · exact row616
  · exact row157
  · exact row400
  · exact row583
  · exact row610
  · exact row151
  · exact row394

end Seven.GateCore.K4CompactBank1
