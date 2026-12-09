module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan15
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan26
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan36
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan47
public import Draft.Core.GateRowsData.alpha1betaRevClass1325S32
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

namespace Seven.GateCore.alpha1betaRevCompactBank23

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1082 : (packedStencil 10 1082).NamedBank := by
  have cert := CompactRows.cover10_1082
  have equal : alpha1betaRevModes.m1082.bad = Sparsealpha1betaRevPlan15.bad1082 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan15.codes1082 Sparsealpha1betaRevPlan15.d1082
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan15.ok1082

theorem row1811 : (packedStencil 10 1811).NamedBank := by
  have cert := CompactRows.cover10_1811
  have equal : alpha1betaRevModes.m1811.bad = Sparsealpha1betaRevPlan47.bad1811 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan47.codes1811 Sparsealpha1betaRevPlan47.d1811
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan47.ok1811

theorem row596 : (packedStencil 10 596).NamedBank := by
  have cert := CompactRows.cover10_596
  exact SparsePlan.bank_fixed cert 67 (by decide +kernel) (by decide +kernel)

theorem row1325 : (packedStencil 10 1325).NamedBank := by
  have cert := CompactRows.cover10_1325
  let rare : List ℕ := [32,34,48,50]
  have select : ∀ z : Fin (2^(packedStencil 10 1325).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 10 1325).kinds z.val.testBit ∉ rare := by decide +kernel
  have ordinary : SparsePlan.regularWords (packedStencil 10 1325).kinds rare alpha1betaRevModes.m1325.bad =
      Sparsealpha1betaRevPlan36.bad1325 := by decide +kernel
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which
    · apply alpha1betaRevClass1325S32.extension
      rw [which]
      decide +kernel
    · apply alpha1betaRevClass1325S32.extension
      rw [which]
      decide +kernel
    · apply alpha1betaRevClass1325S32.extension
      rw [which]
      decide +kernel
    · apply alpha1betaRevClass1325S32.extension
      rw [which]
      decide +kernel
  · exact ByClass.single (SparsePlan.regular_request Sparsealpha1betaRevPlan36.codes1325 Sparsealpha1betaRevPlan36.d1325
      (by decide +kernel) (by decide +kernel) ordinary Sparsealpha1betaRevPlan36.ok1325 (select z difficult))

theorem row191 : (packedStencil 10 191).NamedBank := by
  have cert := CompactRows.cover10_191
  exact Stencil.NamedBank.empty cert

theorem row920 : (packedStencil 10 920).NamedBank := by
  have cert := CompactRows.cover10_920
  exact Stencil.NamedBank.empty cert

theorem row434 : (packedStencil 10 434).NamedBank := by
  have cert := CompactRows.cover10_434
  exact Stencil.NamedBank.empty cert

theorem row137 : (packedStencil 10 137).NamedBank := by
  have cert := CompactRows.cover10_137
  exact Stencil.NamedBank.empty cert

theorem row866 : (packedStencil 10 866).NamedBank := by
  have cert := CompactRows.cover10_866
  exact Stencil.NamedBank.empty cert

theorem row1595 : (packedStencil 10 1595).NamedBank := by
  have cert := CompactRows.cover10_1595
  exact Stencil.NamedBank.empty cert

theorem row380 : (packedStencil 10 380).NamedBank := by
  have cert := CompactRows.cover10_380
  exact Stencil.NamedBank.empty cert

theorem row1109 : (packedStencil 10 1109).NamedBank := by
  have cert := CompactRows.cover10_1109
  have equal : alpha1betaRevModes.m1109.bad = Sparsealpha1betaRevPlan26.bad1109 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan26.codes1109 Sparsealpha1betaRevPlan26.d1109
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan26.ok1109

def codes : List ℕ := [1082,1811,596,1325,191,920,434,137,866,1595,380,1109]

theorem covered : ∀ w ∈ codes, (packedStencil 10 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1082
  · exact row1811
  · exact row596
  · exact row1325
  · exact row191
  · exact row920
  · exact row434
  · exact row137
  · exact row866
  · exact row1595
  · exact row380
  · exact row1109

end Seven.GateCore.alpha1betaRevCompactBank23
