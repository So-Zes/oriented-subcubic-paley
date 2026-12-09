module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan150
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan202
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan247
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan283
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan299
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan53
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan97
public import Draft.Core.GateRowsData.beta1betaClass3658S1
public import Draft.Core.GateRowsData.beta1betaClass3658S3
public import Draft.Core.GateRowsData.beta1betaClass3658S30
public import Draft.Core.GateRowsData.beta1betaClass3658S5
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read1
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read4
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read0
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
public import Draft.Core.GateFlatDecide
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank41

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row220 : (packedStencil 3 220).NamedBank := by
  have cert := CompactRows.cover3_220
  exact SparsePlan.bank_fixed cert 13 (by flat_decide) (by flat_decide)

theorem row2929 : (packedStencil 3 2929).NamedBank := by
  have cert := CompactRows.cover3_2929
  have equal : beta1betaModes.m2929.bad = Sparsebeta1betaPlan150.bad2929 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan150.codes2929 Sparsebeta1betaPlan150.d2929
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan150.ok2929

theorem row5116 : (packedStencil 3 5116).NamedBank := by
  have cert := CompactRows.cover3_5116
  have equal : beta1betaModes.m5116.bad = Sparsebeta1betaPlan299.bad5116 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan299.codes5116 Sparsebeta1betaPlan299.d5116
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan299.ok5116

theorem row3658 : (packedStencil 3 3658).NamedBank := by
  have cert := CompactRows.cover3_3658
  let rare : List ℕ := [1,3,5,30,33,35,37,62]
  have select : ∀ z : Fin (2^(packedStencil 3 3658).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 3 3658).kinds z.val.testBit ∉ rare := by flat_decide
  have ordinary : SparsePlan.regularWords (packedStencil 3 3658).kinds rare beta1betaModes.m3658.bad =
      Sparsebeta1betaPlan247.bad3658 := by flat_decide
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which | which | which | which | which
    · apply beta1betaClass3658S1.extension
      rw [which]
      flat_decide
    · apply beta1betaClass3658S3.extension
      rw [which]
      flat_decide
    · apply beta1betaClass3658S5.extension
      rw [which]
      flat_decide
    · apply beta1betaClass3658S30.extension
      rw [which]
      flat_decide
    · apply beta1betaClass3658S1.extension
      rw [which]
      flat_decide
    · apply beta1betaClass3658S3.extension
      rw [which]
      flat_decide
    · apply beta1betaClass3658S5.extension
      rw [which]
      flat_decide
    · apply beta1betaClass3658S30.extension
      rw [which]
      flat_decide
  · exact ByClass.single (SparsePlan.regular_request Sparsebeta1betaPlan247.codes3658 Sparsebeta1betaPlan247.d3658
      (by flat_decide) (by flat_decide) ordinary Sparsebeta1betaPlan247.ok3658 (select z difficult))

theorem row2443 : (packedStencil 3 2443).NamedBank := by
  have cert := CompactRows.cover3_2443
  exact Stencil.NamedBank.empty cert

theorem row4630 : (packedStencil 3 4630).NamedBank := by
  have cert := CompactRows.cover3_4630
  have equal : beta1betaModes.m4630.bad = Sparsebeta1betaPlan283.bad4630 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan283.codes4630 Sparsebeta1betaPlan283.d4630
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan283.ok4630

theorem row985 : (packedStencil 3 985).NamedBank := by
  have cert := CompactRows.cover3_985
  have equal : beta1betaModes.m985.bad = Sparsebeta1betaPlan53.bad985 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan53.codes985 Sparsebeta1betaPlan53.d985
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan53.ok985

theorem row3172 : (packedStencil 3 3172).NamedBank := by
  have cert := CompactRows.cover3_3172
  have equal : beta1betaModes.m3172.bad = Sparsebeta1betaPlan202.bad3172 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan202.codes3172 Sparsebeta1betaPlan202.d3172
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan202.ok3172

theorem row1714 : (packedStencil 3 1714).NamedBank := by
  have cert := CompactRows.cover3_1714
  have equal : beta1betaModes.m1714.bad = Sparsebeta1betaPlan97.bad1714 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan97.codes1714 Sparsebeta1betaPlan97.d1714
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan97.ok1714

theorem row2686 : (packedStencil 3 2686).NamedBank := by
  have cert := CompactRows.cover3_2686
  exact SparsePlan.bank_fixed cert 193 (by flat_decide) (by flat_decide)

theorem row1228 : (packedStencil 3 1228).NamedBank := by
  have cert := CompactRows.cover3_1228
  exact SparsePlan.bank_fixed cert 193 (by flat_decide) (by flat_decide)

theorem row2281 : (packedStencil 3 2281).NamedBank := by
  have cert := CompactRows.cover3_2281
  exact SparsePlan.bank_fixed cert 161 (by flat_decide) (by flat_decide)

def codes : List ℕ := [220,2929,5116,3658,2443,4630,985,3172,1714,2686,1228,2281]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row220
  · exact row2929
  · exact row5116
  · exact row3658
  · exact row2443
  · exact row4630
  · exact row985
  · exact row3172
  · exact row1714
  · exact row2686
  · exact row1228
  · exact row2281

end Seven.GateCore.beta1betaCompactBank41
