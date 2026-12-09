module

public import Draft.Core.GateSparseChart
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan4
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan5
public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Compact2Level0Part4
public import Draft.Core.GateRowsData.Compact2Level0Part5
public import Draft.Core.GateRowsData.Compact2Level1Part7
public import Draft.Core.GateRowsData.Compact2Level1Part8
public import Draft.Core.GateRowsData.Compact2Level1Part9
public import Draft.Core.GateSinglePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.gamma0betaCompactBank0

open GateBits GateTable

theorem row1188 : (packedStencil 2 1188).NamedBank := by
  have cert := CompactRows.cover2_1188
  have equal : gamma0betaModes.m1188.bad = Sparsegamma0betaPlan5.bad1188 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan5.codes1188 Sparsegamma0betaPlan5.d1188
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan5.ok1188

theorem row1656 : (packedStencil 2 1656).NamedBank := by
  have cert := CompactRows.cover2_1656
  exact Stencil.NamedBank.empty cert

theorem row1170 : (packedStencil 2 1170).NamedBank := by
  have cert := CompactRows.cover2_1170
  have equal : gamma0betaModes.m1170.bad = Sparsegamma0betaPlan5.bad1170 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan5.codes1170 Sparsegamma0betaPlan5.d1170
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan5.ok1170

theorem row684 : (packedStencil 2 684).NamedBank := by
  have cert := CompactRows.cover2_684
  exact Stencil.NamedBank.empty cert

theorem row1602 : (packedStencil 2 1602).NamedBank := by
  have cert := CompactRows.cover2_1602
  exact Stencil.NamedBank.empty cert

theorem row1116 : (packedStencil 2 1116).NamedBank := by
  have cert := CompactRows.cover2_1116
  have equal : gamma0betaModes.m1116.bad = Sparsegamma0betaPlan4.bad1116 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan4.codes1116 Sparsegamma0betaPlan4.d1116
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan4.ok1116

theorem row630 : (packedStencil 2 630).NamedBank := by
  have cert := CompactRows.cover2_630
  exact Stencil.NamedBank.empty cert

theorem row954 : (packedStencil 2 954).NamedBank := by
  have cert := CompactRows.cover2_954
  exact Stencil.NamedBank.empty cert

theorem row468 : (packedStencil 2 468).NamedBank := by
  have cert := CompactRows.cover2_468
  exact Stencil.NamedBank.empty cert

theorem row1152 : (packedStencil 2 1152).NamedBank := by
  have cert := CompactRows.cover2_1152
  have equal : gamma0betaModes.m1152.bad = Sparsegamma0betaPlan4.bad1152 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan4.codes1152 Sparsegamma0betaPlan4.d1152
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan4.ok1152

theorem row1584 : (packedStencil 2 1584).NamedBank := by
  have cert := CompactRows.cover2_1584
  exact Stencil.NamedBank.empty cert

theorem row1098 : (packedStencil 2 1098).NamedBank := by
  have cert := CompactRows.cover2_1098
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [1188,1656,1170,684,1602,1116,630,954,468,1152,1584,1098]

theorem covered : ∀ w ∈ codes, (packedStencil 2 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1188
  · exact row1656
  · exact row1170
  · exact row684
  · exact row1602
  · exact row1116
  · exact row630
  · exact row954
  · exact row468
  · exact row1152
  · exact row1584
  · exact row1098

end Seven.GateCore.gamma0betaCompactBank0
