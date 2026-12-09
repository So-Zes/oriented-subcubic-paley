module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.AlphaScalarReading0
public import Draft.Core.GateRowsData.AlphaScalarReading1
public import Draft.Core.GateRowsData.AlphaScalarReading2
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan10
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan30
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan4
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan41
public import Draft.Core.GateRowsData.alpha1betaClass1813S61
public import Draft.Core.GateRowsData.alpha1betaModesPart3
public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.alpha1betaTransportLevel1Read0
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.alpha1betaCompactBank7

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row613 : (packedStencil 1 613).NamedBank := by
  have cert := CompactRows.cover1_613
  have equal : alpha1betaModes.m613.bad = Sparsealpha1betaPlan4.bad613 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan4.codes613 Sparsealpha1betaPlan4.d613
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan4.ok613

theorem row208 : (packedStencil 1 208).NamedBank := by
  have cert := CompactRows.cover1_208
  exact Stencil.NamedBank.empty cert

theorem row802 : (packedStencil 1 802).NamedBank := by
  have cert := CompactRows.cover1_802
  exact Stencil.NamedBank.empty cert

theorem row316 : (packedStencil 1 316).NamedBank := by
  have cert := CompactRows.cover1_316
  exact Stencil.NamedBank.empty cert

theorem row883 : (packedStencil 1 883).NamedBank := by
  have cert := CompactRows.cover1_883
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

theorem row397 : (packedStencil 1 397).NamedBank := by
  have cert := CompactRows.cover1_397
  exact SparsePlan.bank_fixed cert 101 (by decide +kernel) (by decide +kernel)

theorem row1624 : (packedStencil 1 1624).NamedBank := by
  have cert := CompactRows.cover1_1624
  exact Stencil.NamedBank.empty cert

theorem row1138 : (packedStencil 1 1138).NamedBank := by
  have cert := CompactRows.cover1_1138
  exact SparsePlan.bank_fixed cert 135 (by decide +kernel) (by decide +kernel)

theorem row652 : (packedStencil 1 652).NamedBank := by
  have cert := CompactRows.cover1_652
  exact Stencil.NamedBank.empty cert

theorem row1084 : (packedStencil 1 1084).NamedBank := by
  have cert := CompactRows.cover1_1084
  have equal : alpha1betaModes.m1084.bad = Sparsealpha1betaPlan10.bad1084 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan10.codes1084 Sparsealpha1betaPlan10.d1084
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan10.ok1084

theorem row1813 : (packedStencil 1 1813).NamedBank := by
  have cert := CompactRows.cover1_1813
  let rare : List ℕ := [61,125]
  have select : ∀ z : Fin (2^(packedStencil 1 1813).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 1 1813).kinds z.val.testBit ∉ rare := by decide +kernel
  have ordinary : SparsePlan.regularWords (packedStencil 1 1813).kinds rare alpha1betaModes.m1813.bad =
      Sparsealpha1betaPlan41.bad1813 := by decide +kernel
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which
    · apply alpha1betaClass1813S61.extension
      rw [which]
      decide +kernel
    · apply alpha1betaClass1813S61.extension
      rw [which]
      decide +kernel
  · exact ByClass.single (SparsePlan.regular_request Sparsealpha1betaPlan41.codes1813 Sparsealpha1betaPlan41.d1813
      (by decide +kernel) (by decide +kernel) ordinary Sparsealpha1betaPlan41.ok1813 (select z difficult))

theorem row1327 : (packedStencil 1 1327).NamedBank := by
  have cert := CompactRows.cover1_1327
  have equal : alpha1betaModes.m1327.bad = Sparsealpha1betaPlan30.bad1327 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan30.codes1327 Sparsealpha1betaPlan30.d1327
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan30.ok1327

def codes : List ℕ := [613,208,802,316,883,397,1624,1138,652,1084,1813,1327]

theorem covered : ∀ w ∈ codes, (packedStencil 1 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row613
  · exact row208
  · exact row802
  · exact row316
  · exact row883
  · exact row397
  · exact row1624
  · exact row1138
  · exact row652
  · exact row1084
  · exact row1813
  · exact row1327

end Seven.GateCore.alpha1betaCompactBank7
