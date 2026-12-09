module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan114
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan116
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan118
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan167
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan33
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan37
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan45
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan53
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan56
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan71
public import Draft.Core.GateRowsData.beta1betaClass606S34
public import Draft.Core.GateRowsData.beta1betaClass606S45
public import Draft.Core.GateRowsData.beta1betaClass606S60
public import Draft.Core.GateRowsData.beta1betaClass606S61
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read1
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
public import Draft.Core.GateFlatDecide
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank16

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1092 : (packedStencil 3 1092).NamedBank := by
  have cert := CompactRows.cover3_1092
  have equal : beta1betaModes.m1092.bad = Sparsebeta1betaPlan71.bad1092 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan71.codes1092 Sparsebeta1betaPlan71.d1092
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan71.ok1092

theorem row606 : (packedStencil 3 606).NamedBank := by
  have cert := CompactRows.cover3_606
  let rare : List ℕ := [34,45,60,61,98,109,124,125]
  have select : ∀ z : Fin (2^(packedStencil 3 606).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 3 606).kinds z.val.testBit ∉ rare := by flat_decide
  have ordinary : SparsePlan.regularWords (packedStencil 3 606).kinds rare beta1betaModes.m606.bad =
      Sparsebeta1betaPlan45.bad606 := by flat_decide
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which | which | which | which | which
    · apply beta1betaClass606S34.extension
      rw [which]
      flat_decide
    · apply beta1betaClass606S45.extension
      rw [which]
      flat_decide
    · apply beta1betaClass606S60.extension
      rw [which]
      flat_decide
    · apply beta1betaClass606S61.extension
      rw [which]
      flat_decide
    · apply beta1betaClass606S34.extension
      rw [which]
      flat_decide
    · apply beta1betaClass606S45.extension
      rw [which]
      flat_decide
    · apply beta1betaClass606S60.extension
      rw [which]
      flat_decide
    · apply beta1betaClass606S61.extension
      rw [which]
      flat_decide
  · exact ByClass.single (SparsePlan.regular_request Sparsebeta1betaPlan45.codes606 Sparsebeta1betaPlan45.d606
      (by flat_decide) (by flat_decide) ordinary Sparsebeta1betaPlan45.ok606 (select z difficult))

theorem row2388 : (packedStencil 3 2388).NamedBank := by
  have cert := CompactRows.cover3_2388
  have equal : beta1betaModes.m2388.bad = Sparsebeta1betaPlan116.bad2388 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan116.codes2388 Sparsebeta1betaPlan116.d2388
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan116.ok2388

theorem row930 : (packedStencil 3 930).NamedBank := by
  have cert := CompactRows.cover3_930
  have equal : beta1betaModes.m930.bad = Sparsebeta1betaPlan53.bad930 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan53.codes930 Sparsebeta1betaPlan53.d930
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan53.ok930

theorem row444 : (packedStencil 3 444).NamedBank := by
  have cert := CompactRows.cover3_444
  have equal : beta1betaModes.m444.bad = Sparsebeta1betaPlan33.bad444 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan33.codes444 Sparsebeta1betaPlan33.d444
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan33.ok444

theorem row4440 : (packedStencil 3 4440).NamedBank := by
  have cert := CompactRows.cover3_4440
  exact SparsePlan.bank_fixed cert 227 (by flat_decide) (by flat_decide)

theorem row2982 : (packedStencil 3 2982).NamedBank := by
  have cert := CompactRows.cover3_2982
  have equal : beta1betaModes.m2982.bad = Sparsebeta1betaPlan167.bad2982 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan167.codes2982 Sparsebeta1betaPlan167.d2982
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan167.ok2982

theorem row1524 : (packedStencil 3 1524).NamedBank := by
  have cert := CompactRows.cover3_1524
  exact SparsePlan.bank_fixed cert 169 (by flat_decide) (by flat_decide)

theorem row2496 : (packedStencil 3 2496).NamedBank := by
  have cert := CompactRows.cover3_2496
  have equal : beta1betaModes.m2496.bad = Sparsebeta1betaPlan118.bad2496 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan118.codes2496 Sparsebeta1betaPlan118.d2496
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan118.ok2496

theorem row1038 : (packedStencil 3 1038).NamedBank := by
  have cert := CompactRows.cover3_1038
  have equal : beta1betaModes.m1038.bad = Sparsebeta1betaPlan56.bad1038 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan56.codes1038 Sparsebeta1betaPlan56.d1038
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan56.ok1038

theorem row552 : (packedStencil 3 552).NamedBank := by
  have cert := CompactRows.cover3_552
  have equal : beta1betaModes.m552.bad = Sparsebeta1betaPlan37.bad552 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan37.codes552 Sparsebeta1betaPlan37.d552
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan37.ok552

theorem row2334 : (packedStencil 3 2334).NamedBank := by
  have cert := CompactRows.cover3_2334
  have equal : beta1betaModes.m2334.bad = Sparsebeta1betaPlan114.bad2334 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan114.codes2334 Sparsebeta1betaPlan114.d2334
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan114.ok2334

def codes : List ℕ := [1092,606,2388,930,444,4440,2982,1524,2496,1038,552,2334]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1092
  · exact row606
  · exact row2388
  · exact row930
  · exact row444
  · exact row4440
  · exact row2982
  · exact row1524
  · exact row2496
  · exact row1038
  · exact row552
  · exact row2334

end Seven.GateCore.beta1betaCompactBank16
