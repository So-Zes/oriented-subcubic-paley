module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan25
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan3
public import Draft.Core.GateRowsData.alpha1betaRevModes
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read0
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read1
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read2
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read3
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read4
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel2Read0
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.alpha1betaRevCompactBank6

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1101 : (packedStencil 10 1101).NamedBank := by
  have cert := CompactRows.cover10_1101
  have equal : alpha1betaRevModes.m1101.bad = Sparsealpha1betaRevPlan25.bad1101 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan25.codes1101 Sparsealpha1betaRevPlan25.d1101
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan25.ok1101

theorem row615 : (packedStencil 10 615).NamedBank := by
  have cert := CompactRows.cover10_615
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

theorem row210 : (packedStencil 10 210).NamedBank := by
  have cert := CompactRows.cover10_210
  exact Stencil.NamedBank.empty cert

theorem row804 : (packedStencil 10 804).NamedBank := by
  have cert := CompactRows.cover10_804
  exact Stencil.NamedBank.empty cert

theorem row318 : (packedStencil 10 318).NamedBank := by
  have cert := CompactRows.cover10_318
  exact Stencil.NamedBank.empty cert

theorem row156 : (packedStencil 10 156).NamedBank := by
  have cert := CompactRows.cover10_156
  exact Stencil.NamedBank.empty cert

theorem row885 : (packedStencil 10 885).NamedBank := by
  have cert := CompactRows.cover10_885
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

theorem row399 : (packedStencil 10 399).NamedBank := by
  have cert := CompactRows.cover10_399
  have equal : alpha1betaRevModes.m399.bad = Sparsealpha1betaRevPlan3.bad399 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan3.codes399 Sparsealpha1betaRevPlan3.d399
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan3.ok399

theorem row1626 : (packedStencil 10 1626).NamedBank := by
  have cert := CompactRows.cover10_1626
  exact Stencil.NamedBank.empty cert

theorem row1140 : (packedStencil 10 1140).NamedBank := by
  have cert := CompactRows.cover10_1140
  exact Stencil.NamedBank.empty cert

theorem row654 : (packedStencil 10 654).NamedBank := by
  have cert := CompactRows.cover10_654
  exact Stencil.NamedBank.empty cert

theorem row924 : (packedStencil 10 924).NamedBank := by
  have cert := CompactRows.cover10_924
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [1101,615,210,804,318,156,885,399,1626,1140,654,924]

theorem covered : ∀ w ∈ codes, (packedStencil 10 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1101
  · exact row615
  · exact row210
  · exact row804
  · exact row318
  · exact row156
  · exact row885
  · exact row399
  · exact row1626
  · exact row1140
  · exact row654
  · exact row924

end Seven.GateCore.alpha1betaRevCompactBank6
