module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.BetaScalarReading3
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan102
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan109
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan120
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan172
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan222
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan235
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan259
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan269
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan287
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan311
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan59
public import Draft.Core.GateRowsData.beta1betaClass3252S81
public import Draft.Core.GateRowsData.beta1betaClass3252S83
public import Draft.Core.GateRowsData.beta1betaClass3252S92
public import Draft.Core.GateRowsData.beta1betaClass3252S93
public import Draft.Core.GateRowsData.beta1betaModesPart1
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

namespace Seven.GateCore.beta1betaCompactBank13

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row3900 : (packedStencil 3 3900).NamedBank := by
  have cert := CompactRows.cover3_3900
  have equal : beta1betaModes.m3900.bad = Sparsebeta1betaPlan269.bad3900 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan269.codes3900 Sparsebeta1betaPlan269.d3900
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan269.ok3900

theorem row4872 : (packedStencil 3 4872).NamedBank := by
  have cert := CompactRows.cover3_4872
  exact SparsePlan.bank_fixed cert 161 (by flat_decide) (by flat_decide)

theorem row3414 : (packedStencil 3 3414).NamedBank := by
  have cert := CompactRows.cover3_3414
  have equal : beta1betaModes.m3414.bad = Sparsebeta1betaPlan235.bad3414 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan235.codes3414 Sparsebeta1betaPlan235.d3414
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan235.ok3414

theorem row1956 : (packedStencil 3 1956).NamedBank := by
  have cert := CompactRows.cover3_1956
  have equal : beta1betaModes.m1956.bad = Sparsebeta1betaPlan109.bad1956 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan109.codes1956 Sparsebeta1betaPlan109.d1956
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan109.ok1956

theorem row3009 : (packedStencil 3 3009).NamedBank := by
  have cert := CompactRows.cover3_3009
  have equal : beta1betaModes.m3009.bad = Sparsebeta1betaPlan172.bad3009 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan172.codes3009 Sparsebeta1betaPlan172.d3009
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan172.ok3009

theorem row5196 : (packedStencil 3 5196).NamedBank := by
  have cert := CompactRows.cover3_5196
  have equal : beta1betaModes.m5196.bad = Sparsebeta1betaPlan311.bad5196 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan311.codes5196 Sparsebeta1betaPlan311.d5196
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan311.ok5196

theorem row3738 : (packedStencil 3 3738).NamedBank := by
  have cert := CompactRows.cover3_3738
  have equal : beta1betaModes.m3738.bad = Sparsebeta1betaPlan259.bad3738 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan259.codes3738 Sparsebeta1betaPlan259.d3738
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan259.ok3738

theorem row2523 : (packedStencil 3 2523).NamedBank := by
  have cert := CompactRows.cover3_2523
  have equal : beta1betaModes.m2523.bad = Sparsebeta1betaPlan120.bad2523 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan120.codes2523 Sparsebeta1betaPlan120.d2523
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan120.ok2523

theorem row4710 : (packedStencil 3 4710).NamedBank := by
  have cert := CompactRows.cover3_4710
  have equal : beta1betaModes.m4710.bad = Sparsebeta1betaPlan287.bad4710 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan287.codes4710 Sparsebeta1betaPlan287.d4710
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan287.ok4710

theorem row1065 : (packedStencil 3 1065).NamedBank := by
  have cert := CompactRows.cover3_1065
  have equal : beta1betaModes.m1065.bad = Sparsebeta1betaPlan59.bad1065 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan59.codes1065 Sparsebeta1betaPlan59.d1065
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan59.ok1065

theorem row3252 : (packedStencil 3 3252).NamedBank := by
  have cert := CompactRows.cover3_3252
  let rare : List ℕ := [81,83,92,93]
  have select : ∀ z : Fin (2^(packedStencil 3 3252).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 3 3252).kinds z.val.testBit ∉ rare := by flat_decide
  have ordinary : SparsePlan.regularWords (packedStencil 3 3252).kinds rare beta1betaModes.m3252.bad =
      Sparsebeta1betaPlan222.bad3252 := by flat_decide
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which
    · apply beta1betaClass3252S81.extension
      rw [which]
      flat_decide
    · apply beta1betaClass3252S83.extension
      rw [which]
      flat_decide
    · apply beta1betaClass3252S92.extension
      rw [which]
      flat_decide
    · apply beta1betaClass3252S93.extension
      rw [which]
      flat_decide
  · exact ByClass.single (SparsePlan.regular_request Sparsebeta1betaPlan222.codes3252 Sparsebeta1betaPlan222.d3252
      (by flat_decide) (by flat_decide) ordinary Sparsebeta1betaPlan222.ok3252 (select z difficult))

theorem row1794 : (packedStencil 3 1794).NamedBank := by
  have cert := CompactRows.cover3_1794
  have equal : beta1betaModes.m1794.bad = Sparsebeta1betaPlan102.bad1794 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan102.codes1794 Sparsebeta1betaPlan102.d1794
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan102.ok1794

def codes : List ℕ := [3900,4872,3414,1956,3009,5196,3738,2523,4710,1065,3252,1794]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row3900
  · exact row4872
  · exact row3414
  · exact row1956
  · exact row3009
  · exact row5196
  · exact row3738
  · exact row2523
  · exact row4710
  · exact row1065
  · exact row3252
  · exact row1794

end Seven.GateCore.beta1betaCompactBank13
