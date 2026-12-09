module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan24
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan42
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan6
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

namespace Seven.GateCore.alpha1betaRevCompactBank13

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row631 : (packedStencil 10 631).NamedBank := by
  have cert := CompactRows.cover10_631
  have equal : alpha1betaRevModes.m631.bad = Sparsealpha1betaRevPlan6.bad631 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan6.codes631 Sparsealpha1betaRevPlan6.d631
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan6.ok631

theorem row226 : (packedStencil 10 226).NamedBank := by
  have cert := CompactRows.cover10_226
  exact Stencil.NamedBank.empty cert

theorem row910 : (packedStencil 10 910).NamedBank := by
  have cert := CompactRows.cover10_910
  exact Stencil.NamedBank.empty cert

theorem row424 : (packedStencil 10 424).NamedBank := by
  have cert := CompactRows.cover10_424
  exact Stencil.NamedBank.empty cert

theorem row856 : (packedStencil 10 856).NamedBank := by
  have cert := CompactRows.cover10_856
  exact Stencil.NamedBank.empty cert

theorem row1585 : (packedStencil 10 1585).NamedBank := by
  have cert := CompactRows.cover10_1585
  have equal : alpha1betaRevModes.m1585.bad = Sparsealpha1betaRevPlan42.bad1585 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan42.codes1585 Sparsealpha1betaRevPlan42.d1585
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan42.ok1585

theorem row370 : (packedStencil 10 370).NamedBank := by
  have cert := CompactRows.cover10_370
  exact SparsePlan.bank_fixed cert 101 (by decide +kernel) (by decide +kernel)

theorem row1099 : (packedStencil 10 1099).NamedBank := by
  have cert := CompactRows.cover10_1099
  have equal : alpha1betaRevModes.m1099.bad = Sparsealpha1betaRevPlan24.bad1099 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan24.codes1099 Sparsealpha1betaRevPlan24.d1099
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan24.ok1099

theorem row613 : (packedStencil 10 613).NamedBank := by
  have cert := CompactRows.cover10_613
  have equal : alpha1betaRevModes.m613.bad = Sparsealpha1betaRevPlan6.bad613 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan6.codes613 Sparsealpha1betaRevPlan6.d613
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan6.ok613

theorem row208 : (packedStencil 10 208).NamedBank := by
  have cert := CompactRows.cover10_208
  exact Stencil.NamedBank.empty cert

theorem row802 : (packedStencil 10 802).NamedBank := by
  have cert := CompactRows.cover10_802
  exact Stencil.NamedBank.empty cert

theorem row316 : (packedStencil 10 316).NamedBank := by
  have cert := CompactRows.cover10_316
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [631,226,910,424,856,1585,370,1099,613,208,802,316]

theorem covered : ∀ w ∈ codes, (packedStencil 10 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row631
  · exact row226
  · exact row910
  · exact row424
  · exact row856
  · exact row1585
  · exact row370
  · exact row1099
  · exact row613
  · exact row208
  · exact row802
  · exact row316

end Seven.GateCore.alpha1betaRevCompactBank13
