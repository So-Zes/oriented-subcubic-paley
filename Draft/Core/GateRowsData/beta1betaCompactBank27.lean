module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.BetaScalarReading3
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan104
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan109
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan125
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan177
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan225
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan237
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan261
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan271
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan289
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan294
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan313
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan64
public import Draft.Core.GateRowsData.beta1betaClass3268S82
public import Draft.Core.GateRowsData.beta1betaClass3268S84
public import Draft.Core.GateRowsData.beta1betaClass3268S85
public import Draft.Core.GateRowsData.beta1betaClass3268S86
public import Draft.Core.GateRowsData.beta1betaClass3268S87
public import Draft.Core.GateRowsData.beta1betaClass3268S90
public import Draft.Core.GateRowsData.beta1betaClass3268S94
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read4
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateFlatDecide
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank27

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row3916 : (packedStencil 3 3916).NamedBank := by
  have cert := CompactRows.cover3_3916
  have equal : beta1betaModes.m3916.bad = Sparsebeta1betaPlan271.bad3916 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan271.codes3916 Sparsebeta1betaPlan271.d3916
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan271.ok3916

theorem row4888 : (packedStencil 3 4888).NamedBank := by
  have cert := CompactRows.cover3_4888
  have equal : beta1betaModes.m4888.bad = Sparsebeta1betaPlan294.bad4888 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan294.codes4888 Sparsebeta1betaPlan294.d4888
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan294.ok4888

theorem row3430 : (packedStencil 3 3430).NamedBank := by
  have cert := CompactRows.cover3_3430
  have equal : beta1betaModes.m3430.bad = Sparsebeta1betaPlan237.bad3430 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan237.codes3430 Sparsebeta1betaPlan237.d3430
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan237.ok3430

theorem row1972 : (packedStencil 3 1972).NamedBank := by
  have cert := CompactRows.cover3_1972
  have equal : beta1betaModes.m1972.bad = Sparsebeta1betaPlan109.bad1972 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan109.codes1972 Sparsebeta1betaPlan109.d1972
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan109.ok1972

theorem row3025 : (packedStencil 3 3025).NamedBank := by
  have cert := CompactRows.cover3_3025
  have equal : beta1betaModes.m3025.bad = Sparsebeta1betaPlan177.bad3025 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan177.codes3025 Sparsebeta1betaPlan177.d3025
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan177.ok3025

theorem row5212 : (packedStencil 3 5212).NamedBank := by
  have cert := CompactRows.cover3_5212
  have equal : beta1betaModes.m5212.bad = Sparsebeta1betaPlan313.bad5212 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan313.codes5212 Sparsebeta1betaPlan313.d5212
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan313.ok5212

theorem row3754 : (packedStencil 3 3754).NamedBank := by
  have cert := CompactRows.cover3_3754
  have equal : beta1betaModes.m3754.bad = Sparsebeta1betaPlan261.bad3754 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan261.codes3754 Sparsebeta1betaPlan261.d3754
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan261.ok3754

theorem row2539 : (packedStencil 3 2539).NamedBank := by
  have cert := CompactRows.cover3_2539
  have equal : beta1betaModes.m2539.bad = Sparsebeta1betaPlan125.bad2539 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan125.codes2539 Sparsebeta1betaPlan125.d2539
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan125.ok2539

theorem row4726 : (packedStencil 3 4726).NamedBank := by
  have cert := CompactRows.cover3_4726
  have equal : beta1betaModes.m4726.bad = Sparsebeta1betaPlan289.bad4726 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan289.codes4726 Sparsebeta1betaPlan289.d4726
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan289.ok4726

theorem row1081 : (packedStencil 3 1081).NamedBank := by
  have cert := CompactRows.cover3_1081
  have equal : beta1betaModes.m1081.bad = Sparsebeta1betaPlan64.bad1081 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan64.codes1081 Sparsebeta1betaPlan64.d1081
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan64.ok1081

theorem row3268 : (packedStencil 3 3268).NamedBank := by
  have cert := CompactRows.cover3_3268
  let rare : List ℕ := [82,84,85,86,87,90,94]
  have select : ∀ z : Fin (2^(packedStencil 3 3268).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 3 3268).kinds z.val.testBit ∉ rare := by flat_decide
  have ordinary : SparsePlan.regularWords (packedStencil 3 3268).kinds rare beta1betaModes.m3268.bad =
      Sparsebeta1betaPlan225.bad3268 := by flat_decide
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which | which | which | which
    · apply beta1betaClass3268S82.extension
      rw [which]
      flat_decide
    · apply beta1betaClass3268S84.extension
      rw [which]
      flat_decide
    · apply beta1betaClass3268S85.extension
      rw [which]
      flat_decide
    · apply beta1betaClass3268S86.extension
      rw [which]
      flat_decide
    · apply beta1betaClass3268S87.extension
      rw [which]
      flat_decide
    · apply beta1betaClass3268S90.extension
      rw [which]
      flat_decide
    · apply beta1betaClass3268S94.extension
      rw [which]
      flat_decide
  · exact ByClass.single (SparsePlan.regular_request Sparsebeta1betaPlan225.codes3268 Sparsebeta1betaPlan225.d3268
      (by flat_decide) (by flat_decide) ordinary Sparsebeta1betaPlan225.ok3268 (select z difficult))

theorem row1810 : (packedStencil 3 1810).NamedBank := by
  have cert := CompactRows.cover3_1810
  have equal : beta1betaModes.m1810.bad = Sparsebeta1betaPlan104.bad1810 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan104.codes1810 Sparsebeta1betaPlan104.d1810
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan104.ok1810

def codes : List ℕ := [3916,4888,3430,1972,3025,5212,3754,2539,4726,1081,3268,1810]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row3916
  · exact row4888
  · exact row3430
  · exact row1972
  · exact row3025
  · exact row5212
  · exact row3754
  · exact row2539
  · exact row4726
  · exact row1081
  · exact row3268
  · exact row1810

end Seven.GateCore.beta1betaCompactBank27
