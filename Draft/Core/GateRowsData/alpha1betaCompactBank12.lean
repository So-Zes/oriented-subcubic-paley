module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.AlphaScalarReading0
public import Draft.Core.GateRowsData.AlphaScalarReading1
public import Draft.Core.GateRowsData.AlphaScalarReading2
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan1
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan29
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan40
public import Draft.Core.GateRowsData.alpha1betaClass1325S13
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateRowsData.alpha1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.alpha1betaTransportLevel2Read0
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.alpha1betaCompactBank12

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row367 : (packedStencil 1 367).NamedBank := by
  have cert := CompactRows.cover1_367
  have equal : alpha1betaModes.m367.bad = Sparsealpha1betaPlan1.bad367 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan1.codes367 Sparsealpha1betaPlan1.d367
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan1.ok367

theorem row70 : (packedStencil 1 70).NamedBank := by
  have cert := CompactRows.cover1_70
  exact Stencil.NamedBank.empty cert

theorem row151 : (packedStencil 1 151).NamedBank := by
  have cert := CompactRows.cover1_151
  exact SparsePlan.bank_fixed cert 71 (by decide +kernel) (by decide +kernel)

theorem row754 : (packedStencil 1 754).NamedBank := by
  have cert := CompactRows.cover1_754
  exact Stencil.NamedBank.empty cert

theorem row268 : (packedStencil 1 268).NamedBank := by
  have cert := CompactRows.cover1_268
  exact Stencil.NamedBank.empty cert

theorem row835 : (packedStencil 1 835).NamedBank := by
  have cert := CompactRows.cover1_835
  exact Stencil.NamedBank.empty cert

theorem row349 : (packedStencil 1 349).NamedBank := by
  have cert := CompactRows.cover1_349
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

theorem row52 : (packedStencil 1 52).NamedBank := by
  have cert := CompactRows.cover1_52
  exact Stencil.NamedBank.empty cert

theorem row133 : (packedStencil 1 133).NamedBank := by
  have cert := CompactRows.cover1_133
  exact Stencil.NamedBank.empty cert

theorem row1136 : (packedStencil 1 1136).NamedBank := by
  have cert := CompactRows.cover1_1136
  exact SparsePlan.bank_fixed cert 135 (by decide +kernel) (by decide +kernel)

theorem row1811 : (packedStencil 1 1811).NamedBank := by
  have cert := CompactRows.cover1_1811
  have equal : alpha1betaModes.m1811.bad = Sparsealpha1betaPlan40.bad1811 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan40.codes1811 Sparsealpha1betaPlan40.d1811
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan40.ok1811

theorem row1325 : (packedStencil 1 1325).NamedBank := by
  have cert := CompactRows.cover1_1325
  let rare : List ℕ := [13,15,29,31]
  have select : ∀ z : Fin (2^(packedStencil 1 1325).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 1 1325).kinds z.val.testBit ∉ rare := by decide +kernel
  have ordinary : SparsePlan.regularWords (packedStencil 1 1325).kinds rare alpha1betaModes.m1325.bad =
      Sparsealpha1betaPlan29.bad1325 := by decide +kernel
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which
    · apply alpha1betaClass1325S13.extension
      rw [which]
      decide +kernel
    · apply alpha1betaClass1325S13.extension
      rw [which]
      decide +kernel
    · apply alpha1betaClass1325S13.extension
      rw [which]
      decide +kernel
    · apply alpha1betaClass1325S13.extension
      rw [which]
      decide +kernel
  · exact ByClass.single (SparsePlan.regular_request Sparsealpha1betaPlan29.codes1325 Sparsealpha1betaPlan29.d1325
      (by decide +kernel) (by decide +kernel) ordinary Sparsealpha1betaPlan29.ok1325 (select z difficult))

def codes : List ℕ := [367,70,151,754,268,835,349,52,133,1136,1811,1325]

theorem covered : ∀ w ∈ codes, (packedStencil 1 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row367
  · exact row70
  · exact row151
  · exact row754
  · exact row268
  · exact row835
  · exact row349
  · exact row52
  · exact row133
  · exact row1136
  · exact row1811
  · exact row1325

end Seven.GateCore.alpha1betaCompactBank12
