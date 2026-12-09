module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan31
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan52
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

namespace Seven.GateCore.alpha1betaRevCompactBank10

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row159 : (packedStencil 10 159).NamedBank := by
  have cert := CompactRows.cover10_159
  exact Stencil.NamedBank.empty cert

theorem row919 : (packedStencil 10 919).NamedBank := by
  have cert := CompactRows.cover10_919
  exact Stencil.NamedBank.empty cert

theorem row1648 : (packedStencil 10 1648).NamedBank := by
  have cert := CompactRows.cover10_1648
  exact Stencil.NamedBank.empty cert

theorem row433 : (packedStencil 10 433).NamedBank := by
  have cert := CompactRows.cover10_433
  exact Stencil.NamedBank.empty cert

theorem row1162 : (packedStencil 10 1162).NamedBank := by
  have cert := CompactRows.cover10_1162
  have equal : alpha1betaRevModes.m1162.bad = Sparsealpha1betaRevPlan31.bad1162 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan31.codes1162 Sparsealpha1betaRevPlan31.d1162
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan31.ok1162

theorem row676 : (packedStencil 10 676).NamedBank := by
  have cert := CompactRows.cover10_676
  exact Stencil.NamedBank.empty cert

theorem row865 : (packedStencil 10 865).NamedBank := by
  have cert := CompactRows.cover10_865
  exact Stencil.NamedBank.empty cert

theorem row1594 : (packedStencil 10 1594).NamedBank := by
  have cert := CompactRows.cover10_1594
  exact Stencil.NamedBank.empty cert

theorem row379 : (packedStencil 10 379).NamedBank := by
  have cert := CompactRows.cover10_379
  exact Stencil.NamedBank.empty cert

theorem row1108 : (packedStencil 10 1108).NamedBank := by
  have cert := CompactRows.cover10_1108
  exact SparsePlan.bank_fixed cert 101 (by decide +kernel) (by decide +kernel)

theorem row1837 : (packedStencil 10 1837).NamedBank := by
  have cert := CompactRows.cover10_1837
  have equal : alpha1betaRevModes.m1837.bad = Sparsealpha1betaRevPlan52.bad1837 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan52.codes1837 Sparsealpha1betaRevPlan52.d1837
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan52.ok1837

theorem row622 : (packedStencil 10 622).NamedBank := by
  have cert := CompactRows.cover10_622
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [159,919,1648,433,1162,676,865,1594,379,1108,1837,622]

theorem covered : ∀ w ∈ codes, (packedStencil 10 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row159
  · exact row919
  · exact row1648
  · exact row433
  · exact row1162
  · exact row676
  · exact row865
  · exact row1594
  · exact row379
  · exact row1108
  · exact row1837
  · exact row622

end Seven.GateCore.alpha1betaRevCompactBank10
