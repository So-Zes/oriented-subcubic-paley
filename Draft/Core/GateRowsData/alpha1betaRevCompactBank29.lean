module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan0
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan9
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

namespace Seven.GateCore.alpha1betaRevCompactBank29

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row50 : (packedStencil 10 50).NamedBank := by
  have cert := CompactRows.cover10_50
  exact Stencil.NamedBank.empty cert

theorem row131 : (packedStencil 10 131).NamedBank := by
  have cert := CompactRows.cover10_131
  have equal : alpha1betaRevModes.m131.bad = Sparsealpha1betaRevPlan0.bad131 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan0.codes131 Sparsealpha1betaRevPlan0.d131
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan0.ok131

theorem row818 : (packedStencil 10 818).NamedBank := by
  have cert := CompactRows.cover10_818
  exact Stencil.NamedBank.empty cert

theorem row1547 : (packedStencil 10 1547).NamedBank := by
  have cert := CompactRows.cover10_1547
  exact Stencil.NamedBank.empty cert

theorem row332 : (packedStencil 10 332).NamedBank := by
  have cert := CompactRows.cover10_332
  exact Stencil.NamedBank.empty cert

theorem row1061 : (packedStencil 10 1061).NamedBank := by
  have cert := CompactRows.cover10_1061
  have equal : alpha1betaRevModes.m1061.bad = Sparsealpha1betaRevPlan9.bad1061 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan9.codes1061 Sparsealpha1betaRevPlan9.d1061
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan9.ok1061

theorem row575 : (packedStencil 10 575).NamedBank := by
  have cert := CompactRows.cover10_575
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

theorem row764 : (packedStencil 10 764).NamedBank := by
  have cert := CompactRows.cover10_764
  exact SparsePlan.bank_fixed cert 37 (by decide +kernel) (by decide +kernel)

theorem row278 : (packedStencil 10 278).NamedBank := by
  have cert := CompactRows.cover10_278
  exact Stencil.NamedBank.empty cert

theorem row116 : (packedStencil 10 116).NamedBank := by
  have cert := CompactRows.cover10_116
  exact Stencil.NamedBank.empty cert

theorem row845 : (packedStencil 10 845).NamedBank := by
  have cert := CompactRows.cover10_845
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

theorem row359 : (packedStencil 10 359).NamedBank := by
  have cert := CompactRows.cover10_359
  exact SparsePlan.bank_fixed cert 67 (by decide +kernel) (by decide +kernel)

def codes : List ℕ := [50,131,818,1547,332,1061,575,764,278,116,845,359]

theorem covered : ∀ w ∈ codes, (packedStencil 10 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row50
  · exact row131
  · exact row818
  · exact row1547
  · exact row332
  · exact row1061
  · exact row575
  · exact row764
  · exact row278
  · exact row116
  · exact row845
  · exact row359

end Seven.GateCore.alpha1betaRevCompactBank29
