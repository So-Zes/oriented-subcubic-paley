module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.BetaScalarReading3
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan117
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan135
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan154
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan188
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan209
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan251
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan284
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan303
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan76
public import Draft.Core.GateRowsData.beta1betaClass5134S1
public import Draft.Core.GateRowsData.beta1betaClass5134S33
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read1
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

namespace Seven.GateCore.beta1betaCompactBank38

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row4540 : (packedStencil 3 4540).NamedBank := by
  have cert := CompactRows.cover3_4540
  exact SparsePlan.bank_fixed cert 227 (by flat_decide) (by flat_decide)

theorem row3082 : (packedStencil 3 3082).NamedBank := by
  have cert := CompactRows.cover3_3082
  have equal : beta1betaModes.m3082.bad = Sparsebeta1betaPlan188.bad3082 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan188.codes3082 Sparsebeta1betaPlan188.d3082
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan188.ok3082

theorem row1624 : (packedStencil 3 1624).NamedBank := by
  have cert := CompactRows.cover3_1624
  exact SparsePlan.bank_fixed cert 45 (by flat_decide) (by flat_decide)

theorem row2596 : (packedStencil 3 2596).NamedBank := by
  have cert := CompactRows.cover3_2596
  have equal : beta1betaModes.m2596.bad = Sparsebeta1betaPlan135.bad2596 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan135.codes2596 Sparsebeta1betaPlan135.d2596
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan135.ok2596

theorem row1138 : (packedStencil 3 1138).NamedBank := by
  have cert := CompactRows.cover3_1138
  have equal : beta1betaModes.m1138.bad = Sparsebeta1betaPlan76.bad1138 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan76.codes1138 Sparsebeta1betaPlan76.d1138
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan76.ok1138

theorem row2947 : (packedStencil 3 2947).NamedBank := by
  have cert := CompactRows.cover3_2947
  have equal : beta1betaModes.m2947.bad = Sparsebeta1betaPlan154.bad2947 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan154.codes2947 Sparsebeta1betaPlan154.d2947
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan154.ok2947

theorem row5134 : (packedStencil 3 5134).NamedBank := by
  have cert := CompactRows.cover3_5134
  let rare : List ℕ := [1,33,65,97]
  have select : ∀ z : Fin (2^(packedStencil 3 5134).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 3 5134).kinds z.val.testBit ∉ rare := by flat_decide
  have ordinary : SparsePlan.regularWords (packedStencil 3 5134).kinds rare beta1betaModes.m5134.bad =
      Sparsebeta1betaPlan303.bad5134 := by flat_decide
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which
    · apply beta1betaClass5134S1.extension
      rw [which]
      flat_decide
    · apply beta1betaClass5134S33.extension
      rw [which]
      flat_decide
    · apply beta1betaClass5134S1.extension
      rw [which]
      flat_decide
    · apply beta1betaClass5134S33.extension
      rw [which]
      flat_decide
  · exact ByClass.single (SparsePlan.regular_request Sparsebeta1betaPlan303.codes5134 Sparsebeta1betaPlan303.d5134
      (by flat_decide) (by flat_decide) ordinary Sparsebeta1betaPlan303.ok5134 (select z difficult))

theorem row3676 : (packedStencil 3 3676).NamedBank := by
  have cert := CompactRows.cover3_3676
  have equal : beta1betaModes.m3676.bad = Sparsebeta1betaPlan251.bad3676 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan251.codes3676 Sparsebeta1betaPlan251.d3676
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan251.ok3676

theorem row2461 : (packedStencil 3 2461).NamedBank := by
  have cert := CompactRows.cover3_2461
  have equal : beta1betaModes.m2461.bad = Sparsebeta1betaPlan117.bad2461 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan117.codes2461 Sparsebeta1betaPlan117.d2461
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan117.ok2461

theorem row4648 : (packedStencil 3 4648).NamedBank := by
  have cert := CompactRows.cover3_4648
  have equal : beta1betaModes.m4648.bad = Sparsebeta1betaPlan284.bad4648 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan284.codes4648 Sparsebeta1betaPlan284.d4648
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan284.ok4648

theorem row1003 : (packedStencil 3 1003).NamedBank := by
  have cert := CompactRows.cover3_1003
  exact SparsePlan.bank_fixed cert 161 (by flat_decide) (by flat_decide)

theorem row3190 : (packedStencil 3 3190).NamedBank := by
  have cert := CompactRows.cover3_3190
  have equal : beta1betaModes.m3190.bad = Sparsebeta1betaPlan209.bad3190 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan209.codes3190 Sparsebeta1betaPlan209.d3190
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan209.ok3190

def codes : List ℕ := [4540,3082,1624,2596,1138,2947,5134,3676,2461,4648,1003,3190]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row4540
  · exact row3082
  · exact row1624
  · exact row2596
  · exact row1138
  · exact row2947
  · exact row5134
  · exact row3676
  · exact row2461
  · exact row4648
  · exact row1003
  · exact row3190

end Seven.GateCore.beta1betaCompactBank38
