module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan15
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

namespace Seven.GateCore.alpha1betaRevCompactBank9

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1563 : (packedStencil 10 1563).NamedBank := by
  have cert := CompactRows.cover10_1563
  exact SparsePlan.bank_fixed cert 37 (by decide +kernel) (by decide +kernel)

theorem row348 : (packedStencil 10 348).NamedBank := by
  have cert := CompactRows.cover10_348
  exact Stencil.NamedBank.empty cert

theorem row1077 : (packedStencil 10 1077).NamedBank := by
  have cert := CompactRows.cover10_1077
  have equal : alpha1betaRevModes.m1077.bad = Sparsealpha1betaRevPlan15.bad1077 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan15.codes1077 Sparsealpha1betaRevPlan15.d1077
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan15.ok1077

theorem row591 : (packedStencil 10 591).NamedBank := by
  have cert := CompactRows.cover10_591
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

theorem row186 : (packedStencil 10 186).NamedBank := by
  have cert := CompactRows.cover10_186
  exact Stencil.NamedBank.empty cert

theorem row51 : (packedStencil 10 51).NamedBank := by
  have cert := CompactRows.cover10_51
  exact Stencil.NamedBank.empty cert

theorem row780 : (packedStencil 10 780).NamedBank := by
  have cert := CompactRows.cover10_780
  exact Stencil.NamedBank.empty cert

theorem row294 : (packedStencil 10 294).NamedBank := by
  have cert := CompactRows.cover10_294
  exact Stencil.NamedBank.empty cert

theorem row132 : (packedStencil 10 132).NamedBank := by
  have cert := CompactRows.cover10_132
  exact Stencil.NamedBank.empty cert

theorem row861 : (packedStencil 10 861).NamedBank := by
  have cert := CompactRows.cover10_861
  exact SparsePlan.bank_fixed cert 67 (by decide +kernel) (by decide +kernel)

theorem row375 : (packedStencil 10 375).NamedBank := by
  have cert := CompactRows.cover10_375
  exact SparsePlan.bank_fixed cert 135 (by decide +kernel) (by decide +kernel)

theorem row78 : (packedStencil 10 78).NamedBank := by
  have cert := CompactRows.cover10_78
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [1563,348,1077,591,186,51,780,294,132,861,375,78]

theorem covered : ∀ w ∈ codes, (packedStencil 10 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1563
  · exact row348
  · exact row1077
  · exact row591
  · exact row186
  · exact row51
  · exact row780
  · exact row294
  · exact row132
  · exact row861
  · exact row375
  · exact row78

end Seven.GateCore.alpha1betaRevCompactBank9
