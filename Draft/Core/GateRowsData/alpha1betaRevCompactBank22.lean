module

public import Draft.Core.GateChunkCover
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

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.alpha1betaRevCompactBank22

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row268 : (packedStencil 10 268).NamedBank := by
  have cert := CompactRows.cover10_268
  exact Stencil.NamedBank.empty cert

theorem row106 : (packedStencil 10 106).NamedBank := by
  have cert := CompactRows.cover10_106
  exact Stencil.NamedBank.empty cert

theorem row835 : (packedStencil 10 835).NamedBank := by
  have cert := CompactRows.cover10_835
  exact Stencil.NamedBank.empty cert

theorem row349 : (packedStencil 10 349).NamedBank := by
  have cert := CompactRows.cover10_349
  exact SparsePlan.bank_fixed cert 101 (by decide +kernel) (by decide +kernel)

theorem row52 : (packedStencil 10 52).NamedBank := by
  have cert := CompactRows.cover10_52
  exact Stencil.NamedBank.empty cert

theorem row133 : (packedStencil 10 133).NamedBank := by
  have cert := CompactRows.cover10_133
  exact Stencil.NamedBank.empty cert

theorem row1622 : (packedStencil 10 1622).NamedBank := by
  have cert := CompactRows.cover10_1622
  exact Stencil.NamedBank.empty cert

theorem row1136 : (packedStencil 10 1136).NamedBank := by
  have cert := CompactRows.cover10_1136
  exact SparsePlan.bank_fixed cert 135 (by decide +kernel) (by decide +kernel)

theorem row650 : (packedStencil 10 650).NamedBank := by
  have cert := CompactRows.cover10_650
  exact Stencil.NamedBank.empty cert

theorem row839 : (packedStencil 10 839).NamedBank := by
  have cert := CompactRows.cover10_839
  exact SparsePlan.bank_fixed cert 161 (by decide +kernel) (by decide +kernel)

theorem row1568 : (packedStencil 10 1568).NamedBank := by
  have cert := CompactRows.cover10_1568
  exact SparsePlan.bank_fixed cert 11 (by decide +kernel) (by decide +kernel)

theorem row353 : (packedStencil 10 353).NamedBank := by
  have cert := CompactRows.cover10_353
  exact SparsePlan.bank_fixed cert 11 (by decide +kernel) (by decide +kernel)

def codes : List ℕ := [268,106,835,349,52,133,1622,1136,650,839,1568,353]

theorem covered : ∀ w ∈ codes, (packedStencil 10 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row268
  · exact row106
  · exact row835
  · exact row349
  · exact row52
  · exact row133
  · exact row1622
  · exact row1136
  · exact row650
  · exact row839
  · exact row1568
  · exact row353

end Seven.GateCore.alpha1betaRevCompactBank22
