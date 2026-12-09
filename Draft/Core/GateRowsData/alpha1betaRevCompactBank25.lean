module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan2
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan8
public import Draft.Core.GateRowsData.alpha1betaRevModes
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read0
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read1
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read2
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read3
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read4
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.alpha1betaRevCompactBank25

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row794 : (packedStencil 10 794).NamedBank := by
  have cert := CompactRows.cover10_794
  exact Stencil.NamedBank.empty cert

theorem row308 : (packedStencil 10 308).NamedBank := by
  have cert := CompactRows.cover10_308
  exact Stencil.NamedBank.empty cert

theorem row146 : (packedStencil 10 146).NamedBank := by
  have cert := CompactRows.cover10_146
  exact Stencil.NamedBank.empty cert

theorem row875 : (packedStencil 10 875).NamedBank := by
  have cert := CompactRows.cover10_875
  exact SparsePlan.bank_fixed cert 67 (by decide +kernel) (by decide +kernel)

theorem row389 : (packedStencil 10 389).NamedBank := by
  have cert := CompactRows.cover10_389
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

theorem row182 : (packedStencil 10 182).NamedBank := by
  have cert := CompactRows.cover10_182
  exact Stencil.NamedBank.empty cert

theorem row128 : (packedStencil 10 128).NamedBank := by
  have cert := CompactRows.cover10_128
  exact Stencil.NamedBank.empty cert

theorem row857 : (packedStencil 10 857).NamedBank := by
  have cert := CompactRows.cover10_857
  have equal : alpha1betaRevModes.m857.bad = Sparsealpha1betaRevPlan8.bad857 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan8.codes857 Sparsealpha1betaRevPlan8.d857
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan8.ok857

theorem row371 : (packedStencil 10 371).NamedBank := by
  have cert := CompactRows.cover10_371
  have equal : alpha1betaRevModes.m371.bad = Sparsealpha1betaRevPlan2.bad371 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan2.codes371 Sparsealpha1betaRevPlan2.d371
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan2.ok371

theorem row74 : (packedStencil 10 74).NamedBank := by
  have cert := CompactRows.cover10_74
  exact Stencil.NamedBank.empty cert

theorem row155 : (packedStencil 10 155).NamedBank := by
  have cert := CompactRows.cover10_155
  exact Stencil.NamedBank.empty cert

theorem row1544 : (packedStencil 10 1544).NamedBank := by
  have cert := CompactRows.cover10_1544
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [794,308,146,875,389,182,128,857,371,74,155,1544]

theorem covered : ∀ w ∈ codes, (packedStencil 10 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row794
  · exact row308
  · exact row146
  · exact row875
  · exact row389
  · exact row182
  · exact row128
  · exact row857
  · exact row371
  · exact row74
  · exact row155
  · exact row1544

end Seven.GateCore.alpha1betaRevCompactBank25
