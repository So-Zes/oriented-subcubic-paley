module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan18
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan29
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan38
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan43
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan49
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan5
public import Draft.Core.GateRowsData.alpha1betaRevClass1333S75
public import Draft.Core.GateRowsData.alpha1betaRevClass1333S78
public import Draft.Core.GateRowsData.alpha1betaRevClass1333S79
public import Draft.Core.GateRowsData.alpha1betaRevClass1333S80
public import Draft.Core.GateRowsData.alpha1betaRevModes
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read0
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read1
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read2
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read3
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read4
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateFlatDecide
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.alpha1betaRevCompactBank12

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1090 : (packedStencil 10 1090).NamedBank := by
  have cert := CompactRows.cover10_1090
  have equal : alpha1betaRevModes.m1090.bad = Sparsealpha1betaRevPlan18.bad1090 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan18.codes1090 Sparsealpha1betaRevPlan18.d1090
    (by flat_decide) (by flat_decide) Sparsealpha1betaRevPlan18.ok1090

theorem row1819 : (packedStencil 10 1819).NamedBank := by
  have cert := CompactRows.cover10_1819
  have equal : alpha1betaRevModes.m1819.bad = Sparsealpha1betaRevPlan49.bad1819 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan49.codes1819 Sparsealpha1betaRevPlan49.d1819
    (by flat_decide) (by flat_decide) Sparsealpha1betaRevPlan49.ok1819

theorem row604 : (packedStencil 10 604).NamedBank := by
  have cert := CompactRows.cover10_604
  have equal : alpha1betaRevModes.m604.bad = Sparsealpha1betaRevPlan5.bad604 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan5.codes604 Sparsealpha1betaRevPlan5.d604
    (by flat_decide) (by flat_decide) Sparsealpha1betaRevPlan5.ok604

theorem row1333 : (packedStencil 10 1333).NamedBank := by
  have cert := CompactRows.cover10_1333
  let rare : List ℕ := [75,78,79,80,107,110,111,112]
  have select : ∀ z : Fin (2^(packedStencil 10 1333).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 10 1333).kinds z.val.testBit ∉ rare := by flat_decide
  have ordinary : SparsePlan.regularWords (packedStencil 10 1333).kinds rare alpha1betaRevModes.m1333.bad =
      Sparsealpha1betaRevPlan38.bad1333 := by flat_decide
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which | which | which | which | which
    · apply alpha1betaRevClass1333S75.extension
      rw [which]
      flat_decide
    · apply alpha1betaRevClass1333S78.extension
      rw [which]
      flat_decide
    · apply alpha1betaRevClass1333S79.extension
      rw [which]
      flat_decide
    · apply alpha1betaRevClass1333S80.extension
      rw [which]
      flat_decide
    · apply alpha1betaRevClass1333S75.extension
      rw [which]
      flat_decide
    · apply alpha1betaRevClass1333S78.extension
      rw [which]
      flat_decide
    · apply alpha1betaRevClass1333S79.extension
      rw [which]
      flat_decide
    · apply alpha1betaRevClass1333S80.extension
      rw [which]
      flat_decide
  · exact ByClass.single (SparsePlan.regular_request Sparsealpha1betaRevPlan38.codes1333 Sparsealpha1betaRevPlan38.d1333
      (by flat_decide) (by flat_decide) ordinary Sparsealpha1betaRevPlan38.ok1333 (select z difficult))

theorem row199 : (packedStencil 10 199).NamedBank := by
  have cert := CompactRows.cover10_199
  exact Stencil.NamedBank.empty cert

theorem row928 : (packedStencil 10 928).NamedBank := by
  have cert := CompactRows.cover10_928
  exact Stencil.NamedBank.empty cert

theorem row442 : (packedStencil 10 442).NamedBank := by
  have cert := CompactRows.cover10_442
  exact Stencil.NamedBank.empty cert

theorem row145 : (packedStencil 10 145).NamedBank := by
  have cert := CompactRows.cover10_145
  exact Stencil.NamedBank.empty cert

theorem row874 : (packedStencil 10 874).NamedBank := by
  have cert := CompactRows.cover10_874
  exact Stencil.NamedBank.empty cert

theorem row1603 : (packedStencil 10 1603).NamedBank := by
  have cert := CompactRows.cover10_1603
  have equal : alpha1betaRevModes.m1603.bad = Sparsealpha1betaRevPlan43.bad1603 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan43.codes1603 Sparsealpha1betaRevPlan43.d1603
    (by flat_decide) (by flat_decide) Sparsealpha1betaRevPlan43.ok1603

theorem row388 : (packedStencil 10 388).NamedBank := by
  have cert := CompactRows.cover10_388
  exact Stencil.NamedBank.empty cert

theorem row1117 : (packedStencil 10 1117).NamedBank := by
  have cert := CompactRows.cover10_1117
  have equal : alpha1betaRevModes.m1117.bad = Sparsealpha1betaRevPlan29.bad1117 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan29.codes1117 Sparsealpha1betaRevPlan29.d1117
    (by flat_decide) (by flat_decide) Sparsealpha1betaRevPlan29.ok1117

def codes : List ℕ := [1090,1819,604,1333,199,928,442,145,874,1603,388,1117]

theorem covered : ∀ w ∈ codes, (packedStencil 10 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1090
  · exact row1819
  · exact row604
  · exact row1333
  · exact row199
  · exact row928
  · exact row442
  · exact row145
  · exact row874
  · exact row1603
  · exact row388
  · exact row1117

end Seven.GateCore.alpha1betaRevCompactBank12
