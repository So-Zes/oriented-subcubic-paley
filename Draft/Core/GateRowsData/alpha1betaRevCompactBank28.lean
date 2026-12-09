module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan2
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan8
public import Draft.Core.GateRowsData.alpha1betaRevModes
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read0
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read1
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read2
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel2Read0
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel3Read0
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.alpha1betaRevCompactBank28

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row176 : (packedStencil 10 176).NamedBank := by
  have cert := CompactRows.cover10_176
  exact Stencil.NamedBank.empty cert

theorem row41 : (packedStencil 10 41).NamedBank := by
  have cert := CompactRows.cover10_41
  exact Stencil.NamedBank.empty cert

theorem row770 : (packedStencil 10 770).NamedBank := by
  have cert := CompactRows.cover10_770
  exact Stencil.NamedBank.empty cert

theorem row284 : (packedStencil 10 284).NamedBank := by
  have cert := CompactRows.cover10_284
  exact Stencil.NamedBank.empty cert

theorem row122 : (packedStencil 10 122).NamedBank := by
  have cert := CompactRows.cover10_122
  exact Stencil.NamedBank.empty cert

theorem row851 : (packedStencil 10 851).NamedBank := by
  have cert := CompactRows.cover10_851
  have equal : alpha1betaRevModes.m851.bad = Sparsealpha1betaRevPlan8.bad851 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan8.codes851 Sparsealpha1betaRevPlan8.d851
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan8.ok851

theorem row365 : (packedStencil 10 365).NamedBank := by
  have cert := CompactRows.cover10_365
  have equal : alpha1betaRevModes.m365.bad = Sparsealpha1betaRevPlan2.bad365 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan2.codes365 Sparsealpha1betaRevPlan2.d365
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan2.ok365

theorem row68 : (packedStencil 10 68).NamedBank := by
  have cert := CompactRows.cover10_68
  exact Stencil.NamedBank.empty cert

theorem row149 : (packedStencil 10 149).NamedBank := by
  have cert := CompactRows.cover10_149
  exact Stencil.NamedBank.empty cert

theorem row104 : (packedStencil 10 104).NamedBank := by
  have cert := CompactRows.cover10_104
  exact Stencil.NamedBank.empty cert

theorem row833 : (packedStencil 10 833).NamedBank := by
  have cert := CompactRows.cover10_833
  exact SparsePlan.bank_fixed cert 67 (by decide +kernel) (by decide +kernel)

theorem row347 : (packedStencil 10 347).NamedBank := by
  have cert := CompactRows.cover10_347
  exact SparsePlan.bank_fixed cert 67 (by decide +kernel) (by decide +kernel)

def codes : List ℕ := [176,41,770,284,122,851,365,68,149,104,833,347]

theorem covered : ∀ w ∈ codes, (packedStencil 10 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row176
  · exact row41
  · exact row770
  · exact row284
  · exact row122
  · exact row851
  · exact row365
  · exact row68
  · exact row149
  · exact row104
  · exact row833
  · exact row347

end Seven.GateCore.alpha1betaRevCompactBank28
