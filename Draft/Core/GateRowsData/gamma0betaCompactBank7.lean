module

public import Draft.Core.GateSparseChart
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan4
public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Compact2Level0Part0
public import Draft.Core.GateRowsData.Compact2Level0Part2
public import Draft.Core.GateRowsData.Compact2Level0Part3
public import Draft.Core.GateRowsData.Compact2Level0Part5
public import Draft.Core.GateRowsData.Compact2Level0Part6
public import Draft.Core.GateRowsData.Compact2Level1Part1
public import Draft.Core.GateRowsData.Compact2Level1Part2
public import Draft.Core.GateRowsData.Compact2Level1Part3
public import Draft.Core.GateRowsData.Compact2Level1Part4
public import Draft.Core.GateRowsData.Compact2Level1Part5
public import Draft.Core.GateRowsData.Compact2Level1Part6
public import Draft.Core.GateRowsData.Compact2Level1Part8
public import Draft.Core.GateSinglePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.gamma0betaCompactBank7

open GateBits GateTable

theorem row910 : (packedStencil 2 910).NamedBank := by
  have cert := CompactRows.cover2_910
  exact Stencil.NamedBank.empty cert

theorem row424 : (packedStencil 2 424).NamedBank := by
  have cert := CompactRows.cover2_424
  exact Stencil.NamedBank.empty cert

theorem row856 : (packedStencil 2 856).NamedBank := by
  have cert := CompactRows.cover2_856
  exact Stencil.NamedBank.empty cert

theorem row370 : (packedStencil 2 370).NamedBank := by
  have cert := CompactRows.cover2_370
  exact Stencil.NamedBank.empty cert

theorem row208 : (packedStencil 2 208).NamedBank := by
  have cert := CompactRows.cover2_208
  exact Stencil.NamedBank.empty cert

theorem row802 : (packedStencil 2 802).NamedBank := by
  have cert := CompactRows.cover2_802
  exact Stencil.NamedBank.empty cert

theorem row316 : (packedStencil 2 316).NamedBank := by
  have cert := CompactRows.cover2_316
  exact Stencil.NamedBank.empty cert

theorem row154 : (packedStencil 2 154).NamedBank := by
  have cert := CompactRows.cover2_154
  exact Stencil.NamedBank.empty cert

theorem row1624 : (packedStencil 2 1624).NamedBank := by
  have cert := CompactRows.cover2_1624
  exact Stencil.NamedBank.empty cert

theorem row1138 : (packedStencil 2 1138).NamedBank := by
  have cert := CompactRows.cover2_1138
  have equal : gamma0betaModes.m1138.bad = Sparsegamma0betaPlan4.bad1138 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan4.codes1138 Sparsegamma0betaPlan4.d1138
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan4.ok1138

theorem row652 : (packedStencil 2 652).NamedBank := by
  have cert := CompactRows.cover2_652
  exact Stencil.NamedBank.empty cert

theorem row841 : (packedStencil 2 841).NamedBank := by
  have cert := CompactRows.cover2_841
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [910,424,856,370,208,802,316,154,1624,1138,652,841]

theorem covered : ∀ w ∈ codes, (packedStencil 2 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row910
  · exact row424
  · exact row856
  · exact row370
  · exact row208
  · exact row802
  · exact row316
  · exact row154
  · exact row1624
  · exact row1138
  · exact row652
  · exact row841

end Seven.GateCore.gamma0betaCompactBank7
