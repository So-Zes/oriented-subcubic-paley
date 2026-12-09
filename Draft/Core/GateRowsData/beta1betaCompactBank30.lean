module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.BetaScalarReading3
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan170
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan221
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan234
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan258
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan268
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan286
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan310
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan320
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan58
public import Draft.Core.GateRowsData.beta1betaClass3898S15
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read4
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
public import Draft.Core.GateFlatDecide
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank30

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row5356 : (packedStencil 3 5356).NamedBank := by
  have cert := CompactRows.cover3_5356
  have equal : beta1betaModes.m5356.bad = Sparsebeta1betaPlan320.bad5356 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan320.codes5356 Sparsebeta1betaPlan320.d5356
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan320.ok5356

theorem row3898 : (packedStencil 3 3898).NamedBank := by
  have cert := CompactRows.cover3_3898
  let rare : List ℕ := [15,47]
  have select : ∀ z : Fin (2^(packedStencil 3 3898).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 3 3898).kinds z.val.testBit ∉ rare := by flat_decide
  have ordinary : SparsePlan.regularWords (packedStencil 3 3898).kinds rare beta1betaModes.m3898.bad =
      Sparsebeta1betaPlan268.bad3898 := by flat_decide
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which
    · apply beta1betaClass3898S15.extension
      rw [which]
      flat_decide
    · apply beta1betaClass3898S15.extension
      rw [which]
      flat_decide
  · exact ByClass.single (SparsePlan.regular_request Sparsebeta1betaPlan268.codes3898 Sparsebeta1betaPlan268.d3898
      (by flat_decide) (by flat_decide) ordinary Sparsebeta1betaPlan268.ok3898 (select z difficult))

theorem row4870 : (packedStencil 3 4870).NamedBank := by
  have cert := CompactRows.cover3_4870
  exact SparsePlan.bank_fixed cert 161 (by flat_decide) (by flat_decide)

theorem row3412 : (packedStencil 3 3412).NamedBank := by
  have cert := CompactRows.cover3_3412
  have equal : beta1betaModes.m3412.bad = Sparsebeta1betaPlan234.bad3412 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan234.codes3412 Sparsebeta1betaPlan234.d3412
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan234.ok3412

theorem row1954 : (packedStencil 3 1954).NamedBank := by
  have cert := CompactRows.cover3_1954
  exact SparsePlan.bank_fixed cert 45 (by flat_decide) (by flat_decide)

theorem row3007 : (packedStencil 3 3007).NamedBank := by
  have cert := CompactRows.cover3_3007
  have equal : beta1betaModes.m3007.bad = Sparsebeta1betaPlan170.bad3007 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan170.codes3007 Sparsebeta1betaPlan170.d3007
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan170.ok3007

theorem row5194 : (packedStencil 3 5194).NamedBank := by
  have cert := CompactRows.cover3_5194
  have equal : beta1betaModes.m5194.bad = Sparsebeta1betaPlan310.bad5194 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan310.codes5194 Sparsebeta1betaPlan310.d5194
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan310.ok5194

theorem row3736 : (packedStencil 3 3736).NamedBank := by
  have cert := CompactRows.cover3_3736
  have equal : beta1betaModes.m3736.bad = Sparsebeta1betaPlan258.bad3736 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan258.codes3736 Sparsebeta1betaPlan258.d3736
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan258.ok3736

theorem row2521 : (packedStencil 3 2521).NamedBank := by
  have cert := CompactRows.cover3_2521
  exact SparsePlan.bank_fixed cert 195 (by flat_decide) (by flat_decide)

theorem row4708 : (packedStencil 3 4708).NamedBank := by
  have cert := CompactRows.cover3_4708
  have equal : beta1betaModes.m4708.bad = Sparsebeta1betaPlan286.bad4708 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan286.codes4708 Sparsebeta1betaPlan286.d4708
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan286.ok4708

theorem row1063 : (packedStencil 3 1063).NamedBank := by
  have cert := CompactRows.cover3_1063
  have equal : beta1betaModes.m1063.bad = Sparsebeta1betaPlan58.bad1063 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan58.codes1063 Sparsebeta1betaPlan58.d1063
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan58.ok1063

theorem row3250 : (packedStencil 3 3250).NamedBank := by
  have cert := CompactRows.cover3_3250
  have equal : beta1betaModes.m3250.bad = Sparsebeta1betaPlan221.bad3250 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan221.codes3250 Sparsebeta1betaPlan221.d3250
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan221.ok3250

def codes : List ℕ := [5356,3898,4870,3412,1954,3007,5194,3736,2521,4708,1063,3250]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row5356
  · exact row3898
  · exact row4870
  · exact row3412
  · exact row1954
  · exact row3007
  · exact row5194
  · exact row3736
  · exact row2521
  · exact row4708
  · exact row1063
  · exact row3250

end Seven.GateCore.beta1betaCompactBank30
