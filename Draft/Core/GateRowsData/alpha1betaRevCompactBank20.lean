module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan12
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan17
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

namespace Seven.GateCore.alpha1betaRevCompactBank20

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row358 : (packedStencil 10 358).NamedBank := by
  have cert := CompactRows.cover10_358
  exact Stencil.NamedBank.empty cert

theorem row1087 : (packedStencil 10 1087).NamedBank := by
  have cert := CompactRows.cover10_1087
  have equal : alpha1betaRevModes.m1087.bad = Sparsealpha1betaRevPlan17.bad1087 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan17.codes1087 Sparsealpha1betaRevPlan17.d1087
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan17.ok1087

theorem row601 : (packedStencil 10 601).NamedBank := by
  have cert := CompactRows.cover10_601
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

theorem row196 : (packedStencil 10 196).NamedBank := by
  have cert := CompactRows.cover10_196
  exact Stencil.NamedBank.empty cert

theorem row142 : (packedStencil 10 142).NamedBank := by
  have cert := CompactRows.cover10_142
  exact Stencil.NamedBank.empty cert

theorem row871 : (packedStencil 10 871).NamedBank := by
  have cert := CompactRows.cover10_871
  exact SparsePlan.bank_fixed cert 71 (by decide +kernel) (by decide +kernel)

theorem row385 : (packedStencil 10 385).NamedBank := by
  have cert := CompactRows.cover10_385
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

theorem row97 : (packedStencil 10 97).NamedBank := by
  have cert := CompactRows.cover10_97
  exact Stencil.NamedBank.empty cert

theorem row826 : (packedStencil 10 826).NamedBank := by
  have cert := CompactRows.cover10_826
  exact Stencil.NamedBank.empty cert

theorem row1555 : (packedStencil 10 1555).NamedBank := by
  have cert := CompactRows.cover10_1555
  exact SparsePlan.bank_fixed cert 13 (by decide +kernel) (by decide +kernel)

theorem row340 : (packedStencil 10 340).NamedBank := by
  have cert := CompactRows.cover10_340
  exact SparsePlan.bank_fixed cert 132 (by decide +kernel) (by decide +kernel)

theorem row1069 : (packedStencil 10 1069).NamedBank := by
  have cert := CompactRows.cover10_1069
  have equal : alpha1betaRevModes.m1069.bad = Sparsealpha1betaRevPlan12.bad1069 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan12.codes1069 Sparsealpha1betaRevPlan12.d1069
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan12.ok1069

def codes : List ℕ := [358,1087,601,196,142,871,385,97,826,1555,340,1069]

theorem covered : ∀ w ∈ codes, (packedStencil 10 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row358
  · exact row1087
  · exact row601
  · exact row196
  · exact row142
  · exact row871
  · exact row385
  · exact row97
  · exact row826
  · exact row1555
  · exact row340
  · exact row1069

end Seven.GateCore.alpha1betaRevCompactBank20
