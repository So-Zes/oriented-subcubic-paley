module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan14
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan8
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

namespace Seven.GateCore.alpha1betaRevCompactBank18

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row103 : (packedStencil 10 103).NamedBank := by
  have cert := CompactRows.cover10_103
  exact Stencil.NamedBank.empty cert

theorem row832 : (packedStencil 10 832).NamedBank := by
  have cert := CompactRows.cover10_832
  exact Stencil.NamedBank.empty cert

theorem row1561 : (packedStencil 10 1561).NamedBank := by
  have cert := CompactRows.cover10_1561
  exact SparsePlan.bank_fixed cert 135 (by decide +kernel) (by decide +kernel)

theorem row346 : (packedStencil 10 346).NamedBank := by
  have cert := CompactRows.cover10_346
  exact Stencil.NamedBank.empty cert

theorem row1075 : (packedStencil 10 1075).NamedBank := by
  have cert := CompactRows.cover10_1075
  have equal : alpha1betaRevModes.m1075.bad = Sparsealpha1betaRevPlan14.bad1075 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan14.codes1075 Sparsealpha1betaRevPlan14.d1075
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan14.ok1075

theorem row589 : (packedStencil 10 589).NamedBank := by
  have cert := CompactRows.cover10_589
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

theorem row184 : (packedStencil 10 184).NamedBank := by
  have cert := CompactRows.cover10_184
  exact Stencil.NamedBank.empty cert

theorem row49 : (packedStencil 10 49).NamedBank := by
  have cert := CompactRows.cover10_49
  exact Stencil.NamedBank.empty cert

theorem row778 : (packedStencil 10 778).NamedBank := by
  have cert := CompactRows.cover10_778
  exact Stencil.NamedBank.empty cert

theorem row292 : (packedStencil 10 292).NamedBank := by
  have cert := CompactRows.cover10_292
  exact Stencil.NamedBank.empty cert

theorem row130 : (packedStencil 10 130).NamedBank := by
  have cert := CompactRows.cover10_130
  exact Stencil.NamedBank.empty cert

theorem row859 : (packedStencil 10 859).NamedBank := by
  have cert := CompactRows.cover10_859
  have equal : alpha1betaRevModes.m859.bad = Sparsealpha1betaRevPlan8.bad859 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan8.codes859 Sparsealpha1betaRevPlan8.d859
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan8.ok859

def codes : List ℕ := [103,832,1561,346,1075,589,184,49,778,292,130,859]

theorem covered : ∀ w ∈ codes, (packedStencil 10 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row103
  · exact row832
  · exact row1561
  · exact row346
  · exact row1075
  · exact row589
  · exact row184
  · exact row49
  · exact row778
  · exact row292
  · exact row130
  · exact row859

end Seven.GateCore.alpha1betaRevCompactBank18
