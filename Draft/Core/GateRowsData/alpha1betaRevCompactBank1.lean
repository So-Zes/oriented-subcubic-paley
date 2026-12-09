module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan23
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan40
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan41
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan51
public import Draft.Core.GateRowsData.alpha1betaRevModes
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

namespace Seven.GateCore.alpha1betaRevCompactBank1

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1359 : (packedStencil 10 1359).NamedBank := by
  have cert := CompactRows.cover10_1359
  have equal : alpha1betaRevModes.m1359.bad = Sparsealpha1betaRevPlan41.bad1359 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan41.codes1359 Sparsealpha1betaRevPlan41.d1359
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan41.ok1359

theorem row954 : (packedStencil 10 954).NamedBank := by
  have cert := CompactRows.cover10_954
  exact Stencil.NamedBank.empty cert

theorem row468 : (packedStencil 10 468).NamedBank := by
  have cert := CompactRows.cover10_468
  exact Stencil.NamedBank.empty cert

theorem row1638 : (packedStencil 10 1638).NamedBank := by
  have cert := CompactRows.cover10_1638
  exact Stencil.NamedBank.empty cert

theorem row1152 : (packedStencil 10 1152).NamedBank := by
  have cert := CompactRows.cover10_1152
  exact SparsePlan.bank_fixed cert 67 (by decide +kernel) (by decide +kernel)

theorem row666 : (packedStencil 10 666).NamedBank := by
  have cert := CompactRows.cover10_666
  exact Stencil.NamedBank.empty cert

theorem row1584 : (packedStencil 10 1584).NamedBank := by
  have cert := CompactRows.cover10_1584
  exact SparsePlan.bank_fixed cert 37 (by decide +kernel) (by decide +kernel)

theorem row1098 : (packedStencil 10 1098).NamedBank := by
  have cert := CompactRows.cover10_1098
  have equal : alpha1betaRevModes.m1098.bad = Sparsealpha1betaRevPlan23.bad1098 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan23.codes1098 Sparsealpha1betaRevPlan23.d1098
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan23.ok1098

theorem row1827 : (packedStencil 10 1827).NamedBank := by
  have cert := CompactRows.cover10_1827
  have equal : alpha1betaRevModes.m1827.bad = Sparsealpha1betaRevPlan51.bad1827 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan51.codes1827 Sparsealpha1betaRevPlan51.d1827
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan51.ok1827

theorem row612 : (packedStencil 10 612).NamedBank := by
  have cert := CompactRows.cover10_612
  exact SparsePlan.bank_fixed cert 193 (by decide +kernel) (by decide +kernel)

theorem row1341 : (packedStencil 10 1341).NamedBank := by
  have cert := CompactRows.cover10_1341
  have equal : alpha1betaRevModes.m1341.bad = Sparsealpha1betaRevPlan40.bad1341 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan40.codes1341 Sparsealpha1betaRevPlan40.d1341
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan40.ok1341

theorem row936 : (packedStencil 10 936).NamedBank := by
  have cert := CompactRows.cover10_936
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [1359,954,468,1638,1152,666,1584,1098,1827,612,1341,936]

theorem covered : ∀ w ∈ codes, (packedStencil 10 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1359
  · exact row954
  · exact row468
  · exact row1638
  · exact row1152
  · exact row666
  · exact row1584
  · exact row1098
  · exact row1827
  · exact row612
  · exact row1341
  · exact row936

end Seven.GateCore.alpha1betaRevCompactBank1
