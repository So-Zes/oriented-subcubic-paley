module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan1
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan21
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan3
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan42
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan5
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan9
public import Draft.Core.GateRowsData.alpha1betaRevClass1093S15
public import Draft.Core.GateRowsData.alpha1betaRevClass1093S189
public import Draft.Core.GateRowsData.alpha1betaRevClass1093S78
public import Draft.Core.GateRowsData.alpha1betaRevClass607S23
public import Draft.Core.GateRowsData.alpha1betaRevClass607S27
public import Draft.Core.GateRowsData.alpha1betaRevClass607S59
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
public import Draft.Core.GateFlatDecide
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.alpha1betaRevCompactBank17

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row850 : (packedStencil 10 850).NamedBank := by
  have cert := CompactRows.cover10_850
  exact SparsePlan.bank_fixed cert 13 (by flat_decide) (by flat_decide)

theorem row1579 : (packedStencil 10 1579).NamedBank := by
  have cert := CompactRows.cover10_1579
  have equal : alpha1betaRevModes.m1579.bad = Sparsealpha1betaRevPlan42.bad1579 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan42.codes1579 Sparsealpha1betaRevPlan42.d1579
    (by flat_decide) (by flat_decide) Sparsealpha1betaRevPlan42.ok1579

theorem row364 : (packedStencil 10 364).NamedBank := by
  have cert := CompactRows.cover10_364
  have equal : alpha1betaRevModes.m364.bad = Sparsealpha1betaRevPlan1.bad364 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan1.codes364 Sparsealpha1betaRevPlan1.d364
    (by flat_decide) (by flat_decide) Sparsealpha1betaRevPlan1.ok364

theorem row1093 : (packedStencil 10 1093).NamedBank := by
  have cert := CompactRows.cover10_1093
  let rare : List ℕ := [15,78,189]
  have select : ∀ z : Fin (2^(packedStencil 10 1093).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 10 1093).kinds z.val.testBit ∉ rare := by flat_decide
  have ordinary : SparsePlan.regularWords (packedStencil 10 1093).kinds rare alpha1betaRevModes.m1093.bad =
      Sparsealpha1betaRevPlan21.bad1093 := by flat_decide
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which
    · apply alpha1betaRevClass1093S15.extension
      rw [which]
      flat_decide
    · apply alpha1betaRevClass1093S78.extension
      rw [which]
      flat_decide
    · apply alpha1betaRevClass1093S189.extension
      rw [which]
      flat_decide
  · exact ByClass.single (SparsePlan.regular_request Sparsealpha1betaRevPlan21.codes1093 Sparsealpha1betaRevPlan21.d1093
      (by flat_decide) (by flat_decide) ordinary Sparsealpha1betaRevPlan21.ok1093 (select z difficult))

theorem row607 : (packedStencil 10 607).NamedBank := by
  have cert := CompactRows.cover10_607
  let rare : List ℕ := [23,27,59,87,91,123]
  have select : ∀ z : Fin (2^(packedStencil 10 607).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 10 607).kinds z.val.testBit ∉ rare := by flat_decide
  have ordinary : SparsePlan.regularWords (packedStencil 10 607).kinds rare alpha1betaRevModes.m607.bad =
      Sparsealpha1betaRevPlan5.bad607 := by flat_decide
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which | which | which
    · apply alpha1betaRevClass607S23.extension
      rw [which]
      flat_decide
    · apply alpha1betaRevClass607S27.extension
      rw [which]
      flat_decide
    · apply alpha1betaRevClass607S59.extension
      rw [which]
      flat_decide
    · apply alpha1betaRevClass607S23.extension
      rw [which]
      flat_decide
    · apply alpha1betaRevClass607S27.extension
      rw [which]
      flat_decide
    · apply alpha1betaRevClass607S59.extension
      rw [which]
      flat_decide
  · exact ByClass.single (SparsePlan.regular_request Sparsealpha1betaRevPlan5.codes607 Sparsealpha1betaRevPlan5.d607
      (by flat_decide) (by flat_decide) ordinary Sparsealpha1betaRevPlan5.ok607 (select z difficult))

theorem row202 : (packedStencil 10 202).NamedBank := by
  have cert := CompactRows.cover10_202
  exact SparsePlan.bank_fixed cert 203 (by flat_decide) (by flat_decide)

theorem row67 : (packedStencil 10 67).NamedBank := by
  have cert := CompactRows.cover10_67
  exact Stencil.NamedBank.empty cert

theorem row796 : (packedStencil 10 796).NamedBank := by
  have cert := CompactRows.cover10_796
  exact Stencil.NamedBank.empty cert

theorem row310 : (packedStencil 10 310).NamedBank := by
  have cert := CompactRows.cover10_310
  exact Stencil.NamedBank.empty cert

theorem row148 : (packedStencil 10 148).NamedBank := by
  have cert := CompactRows.cover10_148
  exact Stencil.NamedBank.empty cert

theorem row877 : (packedStencil 10 877).NamedBank := by
  have cert := CompactRows.cover10_877
  have equal : alpha1betaRevModes.m877.bad = Sparsealpha1betaRevPlan9.bad877 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan9.codes877 Sparsealpha1betaRevPlan9.d877
    (by flat_decide) (by flat_decide) Sparsealpha1betaRevPlan9.ok877

theorem row391 : (packedStencil 10 391).NamedBank := by
  have cert := CompactRows.cover10_391
  have equal : alpha1betaRevModes.m391.bad = Sparsealpha1betaRevPlan3.bad391 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan3.codes391 Sparsealpha1betaRevPlan3.d391
    (by flat_decide) (by flat_decide) Sparsealpha1betaRevPlan3.ok391

def codes : List ℕ := [850,1579,364,1093,607,202,67,796,310,148,877,391]

theorem covered : ∀ w ∈ codes, (packedStencil 10 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row850
  · exact row1579
  · exact row364
  · exact row1093
  · exact row607
  · exact row202
  · exact row67
  · exact row796
  · exact row310
  · exact row148
  · exact row877
  · exact row391

end Seven.GateCore.alpha1betaRevCompactBank17
