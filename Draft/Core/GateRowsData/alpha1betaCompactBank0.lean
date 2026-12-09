module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.AlphaScalarReading0
public import Draft.Core.GateRowsData.AlphaScalarReading1
public import Draft.Core.GateRowsData.AlphaScalarReading2
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan24
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan33
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan34
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan44
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan45
public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.alpha1betaCompactBank0

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1188 : (packedStencil 1 1188).NamedBank := by
  have cert := CompactRows.cover1_1188
  exact Stencil.NamedBank.empty cert

theorem row1656 : (packedStencil 1 1656).NamedBank := by
  have cert := CompactRows.cover1_1656
  exact Stencil.NamedBank.empty cert

theorem row1170 : (packedStencil 1 1170).NamedBank := by
  have cert := CompactRows.cover1_1170
  have equal : alpha1betaModes.m1170.bad = Sparsealpha1betaPlan24.bad1170 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan24.codes1170 Sparsealpha1betaPlan24.d1170
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan24.ok1170

theorem row684 : (packedStencil 1 684).NamedBank := by
  have cert := CompactRows.cover1_684
  exact Stencil.NamedBank.empty cert

theorem row1845 : (packedStencil 1 1845).NamedBank := by
  have cert := CompactRows.cover1_1845
  have equal : alpha1betaModes.m1845.bad = Sparsealpha1betaPlan45.bad1845 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan45.codes1845 Sparsealpha1betaPlan45.d1845
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan45.ok1845

theorem row1359 : (packedStencil 1 1359).NamedBank := by
  have cert := CompactRows.cover1_1359
  have equal : alpha1betaModes.m1359.bad = Sparsealpha1betaPlan34.bad1359 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan34.codes1359 Sparsealpha1betaPlan34.d1359
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan34.ok1359

theorem row954 : (packedStencil 1 954).NamedBank := by
  have cert := CompactRows.cover1_954
  exact Stencil.NamedBank.empty cert

theorem row468 : (packedStencil 1 468).NamedBank := by
  have cert := CompactRows.cover1_468
  exact Stencil.NamedBank.empty cert

theorem row1152 : (packedStencil 1 1152).NamedBank := by
  have cert := CompactRows.cover1_1152
  exact SparsePlan.bank_fixed cert 67 (by decide +kernel) (by decide +kernel)

theorem row1827 : (packedStencil 1 1827).NamedBank := by
  have cert := CompactRows.cover1_1827
  have equal : alpha1betaModes.m1827.bad = Sparsealpha1betaPlan44.bad1827 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan44.codes1827 Sparsealpha1betaPlan44.d1827
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan44.ok1827

theorem row1341 : (packedStencil 1 1341).NamedBank := by
  have cert := CompactRows.cover1_1341
  have equal : alpha1betaModes.m1341.bad = Sparsealpha1betaPlan33.bad1341 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan33.codes1341 Sparsealpha1betaPlan33.d1341
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan33.ok1341

theorem row936 : (packedStencil 1 936).NamedBank := by
  have cert := CompactRows.cover1_936
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [1188,1656,1170,684,1845,1359,954,468,1152,1827,1341,936]

theorem covered : ∀ w ∈ codes, (packedStencil 1 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1188
  · exact row1656
  · exact row1170
  · exact row684
  · exact row1845
  · exact row1359
  · exact row954
  · exact row468
  · exact row1152
  · exact row1827
  · exact row1341
  · exact row936

end Seven.GateCore.alpha1betaCompactBank0
