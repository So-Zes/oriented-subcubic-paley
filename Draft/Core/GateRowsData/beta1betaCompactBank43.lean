module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan113
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan117
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan16
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan160
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan280
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan3
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan36
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan48
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan50
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan55
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan94
public import Draft.Core.GateRowsData.beta1betaClass1498S32
public import Draft.Core.GateRowsData.beta1betaClass1498S33
public import Draft.Core.GateRowsData.beta1betaClass1498S5
public import Draft.Core.GateRowsData.beta1betaClass2956S139
public import Draft.Core.GateRowsData.beta1betaClass2956S201
public import Draft.Core.GateRowsData.beta1betaClass2956S80
public import Draft.Core.GateRowsData.beta1betaClass364S111
public import Draft.Core.GateRowsData.beta1betaClass364S180
public import Draft.Core.GateRowsData.beta1betaClass364S53
public import Draft.Core.GateRowsData.beta1betaClass526S29
public import Draft.Core.GateRowsData.beta1betaClass526S57
public import Draft.Core.GateRowsData.beta1betaClass526S59
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read1
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read1
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
public import Draft.Core.GateFlatDecide
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank43

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row4414 : (packedStencil 3 4414).NamedBank := by
  have cert := CompactRows.cover3_4414
  have equal : beta1betaModes.m4414.bad = Sparsebeta1betaPlan280.bad4414 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan280.codes4414 Sparsebeta1betaPlan280.d4414
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan280.ok4414

theorem row769 : (packedStencil 3 769).NamedBank := by
  have cert := CompactRows.cover3_769
  have equal : beta1betaModes.m769.bad = Sparsebeta1betaPlan48.bad769 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan48.codes769 Sparsebeta1betaPlan48.d769
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan48.ok769

theorem row2956 : (packedStencil 3 2956).NamedBank := by
  have cert := CompactRows.cover3_2956
  let rare : List ℕ := [80,139,201]
  have select : ∀ z : Fin (2^(packedStencil 3 2956).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 3 2956).kinds z.val.testBit ∉ rare := by flat_decide
  have ordinary : SparsePlan.regularWords (packedStencil 3 2956).kinds rare beta1betaModes.m2956.bad =
      Sparsebeta1betaPlan160.bad2956 := by flat_decide
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which
    · apply beta1betaClass2956S80.extension
      rw [which]
      flat_decide
    · apply beta1betaClass2956S139.extension
      rw [which]
      flat_decide
    · apply beta1betaClass2956S201.extension
      rw [which]
      flat_decide
  · exact ByClass.single (SparsePlan.regular_request Sparsebeta1betaPlan160.codes2956 Sparsebeta1betaPlan160.d2956
      (by flat_decide) (by flat_decide) ordinary Sparsebeta1betaPlan160.ok2956 (select z difficult))

theorem row1498 : (packedStencil 3 1498).NamedBank := by
  have cert := CompactRows.cover3_1498
  let rare : List ℕ := [5,32,33,69,96,97]
  have select : ∀ z : Fin (2^(packedStencil 3 1498).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 3 1498).kinds z.val.testBit ∉ rare := by flat_decide
  have ordinary : SparsePlan.regularWords (packedStencil 3 1498).kinds rare beta1betaModes.m1498.bad =
      Sparsebeta1betaPlan94.bad1498 := by flat_decide
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which | which | which
    · apply beta1betaClass1498S5.extension
      rw [which]
      flat_decide
    · apply beta1betaClass1498S32.extension
      rw [which]
      flat_decide
    · apply beta1betaClass1498S33.extension
      rw [which]
      flat_decide
    · apply beta1betaClass1498S5.extension
      rw [which]
      flat_decide
    · apply beta1betaClass1498S32.extension
      rw [which]
      flat_decide
    · apply beta1betaClass1498S33.extension
      rw [which]
      flat_decide
  · exact ByClass.single (SparsePlan.regular_request Sparsebeta1betaPlan94.codes1498 Sparsebeta1betaPlan94.d1498
      (by flat_decide) (by flat_decide) ordinary Sparsebeta1betaPlan94.ok1498 (select z difficult))

theorem row283 : (packedStencil 3 283).NamedBank := by
  have cert := CompactRows.cover3_283
  have equal : beta1betaModes.m283.bad = Sparsebeta1betaPlan3.bad283 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan3.codes283 Sparsebeta1betaPlan3.d283
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan3.ok283

theorem row2470 : (packedStencil 3 2470).NamedBank := by
  have cert := CompactRows.cover3_2470
  have equal : beta1betaModes.m2470.bad = Sparsebeta1betaPlan117.bad2470 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan117.codes2470 Sparsebeta1betaPlan117.d2470
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan117.ok2470

theorem row1012 : (packedStencil 3 1012).NamedBank := by
  have cert := CompactRows.cover3_1012
  have equal : beta1betaModes.m1012.bad = Sparsebeta1betaPlan55.bad1012 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan55.codes1012 Sparsebeta1betaPlan55.d1012
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan55.ok1012

theorem row526 : (packedStencil 3 526).NamedBank := by
  have cert := CompactRows.cover3_526
  let rare : List ℕ := [29,57,59,93,121,123]
  have select : ∀ z : Fin (2^(packedStencil 3 526).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 3 526).kinds z.val.testBit ∉ rare := by flat_decide
  have ordinary : SparsePlan.regularWords (packedStencil 3 526).kinds rare beta1betaModes.m526.bad =
      Sparsebeta1betaPlan36.bad526 := by flat_decide
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which | which | which
    · apply beta1betaClass526S29.extension
      rw [which]
      flat_decide
    · apply beta1betaClass526S57.extension
      rw [which]
      flat_decide
    · apply beta1betaClass526S59.extension
      rw [which]
      flat_decide
    · apply beta1betaClass526S29.extension
      rw [which]
      flat_decide
    · apply beta1betaClass526S57.extension
      rw [which]
      flat_decide
    · apply beta1betaClass526S59.extension
      rw [which]
      flat_decide
  · exact ByClass.single (SparsePlan.regular_request Sparsebeta1betaPlan36.codes526 Sparsebeta1betaPlan36.d526
      (by flat_decide) (by flat_decide) ordinary Sparsebeta1betaPlan36.ok526 (select z difficult))

theorem row121 : (packedStencil 3 121).NamedBank := by
  have cert := CompactRows.cover3_121
  exact SparsePlan.bank_fixed cert 13 (by flat_decide) (by flat_decide)

theorem row2308 : (packedStencil 3 2308).NamedBank := by
  have cert := CompactRows.cover3_2308
  have equal : beta1betaModes.m2308.bad = Sparsebeta1betaPlan113.bad2308 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan113.codes2308 Sparsebeta1betaPlan113.d2308
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan113.ok2308

theorem row850 : (packedStencil 3 850).NamedBank := by
  have cert := CompactRows.cover3_850
  have equal : beta1betaModes.m850.bad = Sparsebeta1betaPlan50.bad850 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan50.codes850 Sparsebeta1betaPlan50.d850
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan50.ok850

theorem row364 : (packedStencil 3 364).NamedBank := by
  have cert := CompactRows.cover3_364
  let rare : List ℕ := [53,111,180]
  have select : ∀ z : Fin (2^(packedStencil 3 364).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 3 364).kinds z.val.testBit ∉ rare := by flat_decide
  have ordinary : SparsePlan.regularWords (packedStencil 3 364).kinds rare beta1betaModes.m364.bad =
      Sparsebeta1betaPlan16.bad364 := by flat_decide
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which
    · apply beta1betaClass364S53.extension
      rw [which]
      flat_decide
    · apply beta1betaClass364S111.extension
      rw [which]
      flat_decide
    · apply beta1betaClass364S180.extension
      rw [which]
      flat_decide
  · exact ByClass.single (SparsePlan.regular_request Sparsebeta1betaPlan16.codes364 Sparsebeta1betaPlan16.d364
      (by flat_decide) (by flat_decide) ordinary Sparsebeta1betaPlan16.ok364 (select z difficult))

def codes : List ℕ := [4414,769,2956,1498,283,2470,1012,526,121,2308,850,364]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row4414
  · exact row769
  · exact row2956
  · exact row1498
  · exact row283
  · exact row2470
  · exact row1012
  · exact row526
  · exact row121
  · exact row2308
  · exact row850
  · exact row364

end Seven.GateCore.beta1betaCompactBank43
