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

namespace Seven.GateCore.alpha1betaRevCompactBank14

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row154 : (packedStencil 10 154).NamedBank := by
  have cert := CompactRows.cover10_154
  exact Stencil.NamedBank.empty cert

theorem row883 : (packedStencil 10 883).NamedBank := by
  have cert := CompactRows.cover10_883
  exact SparsePlan.bank_fixed cert 101 (by decide +kernel) (by decide +kernel)

theorem row397 : (packedStencil 10 397).NamedBank := by
  have cert := CompactRows.cover10_397
  exact SparsePlan.bank_fixed cert 101 (by decide +kernel) (by decide +kernel)

theorem row895 : (packedStencil 10 895).NamedBank := by
  have cert := CompactRows.cover10_895
  exact Stencil.NamedBank.empty cert

theorem row1624 : (packedStencil 10 1624).NamedBank := by
  have cert := CompactRows.cover10_1624
  exact Stencil.NamedBank.empty cert

theorem row409 : (packedStencil 10 409).NamedBank := by
  have cert := CompactRows.cover10_409
  exact Stencil.NamedBank.empty cert

theorem row1138 : (packedStencil 10 1138).NamedBank := by
  have cert := CompactRows.cover10_1138
  exact SparsePlan.bank_fixed cert 135 (by decide +kernel) (by decide +kernel)

theorem row652 : (packedStencil 10 652).NamedBank := by
  have cert := CompactRows.cover10_652
  exact Stencil.NamedBank.empty cert

theorem row841 : (packedStencil 10 841).NamedBank := by
  have cert := CompactRows.cover10_841
  exact Stencil.NamedBank.empty cert

theorem row1570 : (packedStencil 10 1570).NamedBank := by
  have cert := CompactRows.cover10_1570
  exact SparsePlan.bank_fixed cert 11 (by decide +kernel) (by decide +kernel)

theorem row355 : (packedStencil 10 355).NamedBank := by
  have cert := CompactRows.cover10_355
  exact Stencil.NamedBank.empty cert

theorem row1084 : (packedStencil 10 1084).NamedBank := by
  have cert := CompactRows.cover10_1084
  have equal : alpha1betaRevModes.m1084.bad = Sparsealpha1betaRevPlan15.bad1084 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan15.codes1084 Sparsealpha1betaRevPlan15.d1084
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan15.ok1084

def codes : List ℕ := [154,883,397,895,1624,409,1138,652,841,1570,355,1084]

theorem covered : ∀ w ∈ codes, (packedStencil 10 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row154
  · exact row883
  · exact row397
  · exact row895
  · exact row1624
  · exact row409
  · exact row1138
  · exact row652
  · exact row841
  · exact row1570
  · exact row355
  · exact row1084

end Seven.GateCore.alpha1betaRevCompactBank14
