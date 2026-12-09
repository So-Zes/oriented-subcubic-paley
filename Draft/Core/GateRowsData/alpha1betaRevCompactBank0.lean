module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan28
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan31
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan52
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

namespace Seven.GateCore.alpha1betaRevCompactBank0

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1674 : (packedStencil 10 1674).NamedBank := by
  have cert := CompactRows.cover10_1674
  exact Stencil.NamedBank.empty cert

theorem row1188 : (packedStencil 10 1188).NamedBank := by
  have cert := CompactRows.cover10_1188
  exact Stencil.NamedBank.empty cert

theorem row702 : (packedStencil 10 702).NamedBank := by
  have cert := CompactRows.cover10_702
  exact Stencil.NamedBank.empty cert

theorem row927 : (packedStencil 10 927).NamedBank := by
  have cert := CompactRows.cover10_927
  exact Stencil.NamedBank.empty cert

theorem row1656 : (packedStencil 10 1656).NamedBank := by
  have cert := CompactRows.cover10_1656
  exact Stencil.NamedBank.empty cert

theorem row441 : (packedStencil 10 441).NamedBank := by
  have cert := CompactRows.cover10_441
  exact Stencil.NamedBank.empty cert

theorem row1170 : (packedStencil 10 1170).NamedBank := by
  have cert := CompactRows.cover10_1170
  have equal : alpha1betaRevModes.m1170.bad = Sparsealpha1betaRevPlan31.bad1170 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan31.codes1170 Sparsealpha1betaRevPlan31.d1170
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan31.ok1170

theorem row684 : (packedStencil 10 684).NamedBank := by
  have cert := CompactRows.cover10_684
  exact Stencil.NamedBank.empty cert

theorem row1602 : (packedStencil 10 1602).NamedBank := by
  have cert := CompactRows.cover10_1602
  exact Stencil.NamedBank.empty cert

theorem row1116 : (packedStencil 10 1116).NamedBank := by
  have cert := CompactRows.cover10_1116
  have equal : alpha1betaRevModes.m1116.bad = Sparsealpha1betaRevPlan28.bad1116 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan28.codes1116 Sparsealpha1betaRevPlan28.d1116
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan28.ok1116

theorem row1845 : (packedStencil 10 1845).NamedBank := by
  have cert := CompactRows.cover10_1845
  have equal : alpha1betaRevModes.m1845.bad = Sparsealpha1betaRevPlan52.bad1845 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan52.codes1845 Sparsealpha1betaRevPlan52.d1845
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan52.ok1845

theorem row630 : (packedStencil 10 630).NamedBank := by
  have cert := CompactRows.cover10_630
  exact SparsePlan.bank_fixed cert 193 (by decide +kernel) (by decide +kernel)

def codes : List ℕ := [1674,1188,702,927,1656,441,1170,684,1602,1116,1845,630]

theorem covered : ∀ w ∈ codes, (packedStencil 10 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1674
  · exact row1188
  · exact row702
  · exact row927
  · exact row1656
  · exact row441
  · exact row1170
  · exact row684
  · exact row1602
  · exact row1116
  · exact row1845
  · exact row630

end Seven.GateCore.alpha1betaRevCompactBank0
