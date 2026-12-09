module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan13
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan35
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan46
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

namespace Seven.GateCore.alpha1betaRevCompactBank5

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row345 : (packedStencil 10 345).NamedBank := by
  have cert := CompactRows.cover10_345
  exact Stencil.NamedBank.empty cert

theorem row1074 : (packedStencil 10 1074).NamedBank := by
  have cert := CompactRows.cover10_1074
  have equal : alpha1betaRevModes.m1074.bad = Sparsealpha1betaRevPlan13.bad1074 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan13.codes1074 Sparsealpha1betaRevPlan13.d1074
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan13.ok1074

theorem row1803 : (packedStencil 10 1803).NamedBank := by
  have cert := CompactRows.cover10_1803
  have equal : alpha1betaRevModes.m1803.bad = Sparsealpha1betaRevPlan46.bad1803 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan46.codes1803 Sparsealpha1betaRevPlan46.d1803
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan46.ok1803

theorem row588 : (packedStencil 10 588).NamedBank := by
  have cert := CompactRows.cover10_588
  exact SparsePlan.bank_fixed cert 193 (by decide +kernel) (by decide +kernel)

theorem row1317 : (packedStencil 10 1317).NamedBank := by
  have cert := CompactRows.cover10_1317
  have equal : alpha1betaRevModes.m1317.bad = Sparsealpha1betaRevPlan35.bad1317 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan35.codes1317 Sparsealpha1betaRevPlan35.d1317
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan35.ok1317

theorem row183 : (packedStencil 10 183).NamedBank := by
  have cert := CompactRows.cover10_183
  exact Stencil.NamedBank.empty cert

theorem row912 : (packedStencil 10 912).NamedBank := by
  have cert := CompactRows.cover10_912
  exact Stencil.NamedBank.empty cert

theorem row426 : (packedStencil 10 426).NamedBank := by
  have cert := CompactRows.cover10_426
  exact Stencil.NamedBank.empty cert

theorem row129 : (packedStencil 10 129).NamedBank := by
  have cert := CompactRows.cover10_129
  exact Stencil.NamedBank.empty cert

theorem row858 : (packedStencil 10 858).NamedBank := by
  have cert := CompactRows.cover10_858
  exact Stencil.NamedBank.empty cert

theorem row1587 : (packedStencil 10 1587).NamedBank := by
  have cert := CompactRows.cover10_1587
  exact SparsePlan.bank_fixed cert 13 (by decide +kernel) (by decide +kernel)

theorem row372 : (packedStencil 10 372).NamedBank := by
  have cert := CompactRows.cover10_372
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [345,1074,1803,588,1317,183,912,426,129,858,1587,372]

theorem covered : ∀ w ∈ codes, (packedStencil 10 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row345
  · exact row1074
  · exact row1803
  · exact row588
  · exact row1317
  · exact row183
  · exact row912
  · exact row426
  · exact row129
  · exact row858
  · exact row1587
  · exact row372

end Seven.GateCore.alpha1betaRevCompactBank5
