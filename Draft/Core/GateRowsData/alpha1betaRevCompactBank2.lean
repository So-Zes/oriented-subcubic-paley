module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan31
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

namespace Seven.GateCore.alpha1betaRevCompactBank2

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row450 : (packedStencil 10 450).NamedBank := by
  have cert := CompactRows.cover10_450
  exact Stencil.NamedBank.empty cert

theorem row882 : (packedStencil 10 882).NamedBank := by
  have cert := CompactRows.cover10_882
  exact Stencil.NamedBank.empty cert

theorem row1611 : (packedStencil 10 1611).NamedBank := by
  have cert := CompactRows.cover10_1611
  exact SparsePlan.bank_fixed cert 67 (by decide +kernel) (by decide +kernel)

theorem row396 : (packedStencil 10 396).NamedBank := by
  have cert := CompactRows.cover10_396
  exact Stencil.NamedBank.empty cert

theorem row1125 : (packedStencil 10 1125).NamedBank := by
  have cert := CompactRows.cover10_1125
  have equal : alpha1betaRevModes.m1125.bad = Sparsealpha1betaRevPlan31.bad1125 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan31.codes1125 Sparsealpha1betaRevPlan31.d1125
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan31.ok1125

theorem row639 : (packedStencil 10 639).NamedBank := by
  have cert := CompactRows.cover10_639
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

theorem row921 : (packedStencil 10 921).NamedBank := by
  have cert := CompactRows.cover10_921
  exact Stencil.NamedBank.empty cert

theorem row1650 : (packedStencil 10 1650).NamedBank := by
  have cert := CompactRows.cover10_1650
  exact Stencil.NamedBank.empty cert

theorem row435 : (packedStencil 10 435).NamedBank := by
  have cert := CompactRows.cover10_435
  exact Stencil.NamedBank.empty cert

theorem row1164 : (packedStencil 10 1164).NamedBank := by
  have cert := CompactRows.cover10_1164
  exact Stencil.NamedBank.empty cert

theorem row678 : (packedStencil 10 678).NamedBank := by
  have cert := CompactRows.cover10_678
  exact Stencil.NamedBank.empty cert

theorem row948 : (packedStencil 10 948).NamedBank := by
  have cert := CompactRows.cover10_948
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [450,882,1611,396,1125,639,921,1650,435,1164,678,948]

theorem covered : ∀ w ∈ codes, (packedStencil 10 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row450
  · exact row882
  · exact row1611
  · exact row396
  · exact row1125
  · exact row639
  · exact row921
  · exact row1650
  · exact row435
  · exact row1164
  · exact row678
  · exact row948

end Seven.GateCore.alpha1betaRevCompactBank2
