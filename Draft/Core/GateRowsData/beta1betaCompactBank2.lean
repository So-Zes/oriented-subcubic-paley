module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.BetaScalarReading3
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan110
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan141
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan220
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan243
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan264
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan276
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan279
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan295
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan316
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan328
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan331
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan83
public import Draft.Core.GateRowsData.beta1betaClass3816S4
public import Draft.Core.GateRowsData.beta1betaClass4950S11
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read4
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank2

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2646 : (packedStencil 3 2646).NamedBank := by
  have cert := CompactRows.cover3_2646
  have equal : beta1betaModes.m2646.bad = Sparsebeta1betaPlan141.bad2646 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan141.codes2646 Sparsebeta1betaPlan141.d2646
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan141.ok2646

theorem row1188 : (packedStencil 3 1188).NamedBank := by
  have cert := CompactRows.cover3_1188
  have equal : beta1betaModes.m1188.bad = Sparsebeta1betaPlan83.bad1188 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan83.codes1188 Sparsebeta1betaPlan83.d1188
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan83.ok1188

theorem row5598 : (packedStencil 3 5598).NamedBank := by
  have cert := CompactRows.cover3_5598
  have equal : beta1betaModes.m5598.bad = Sparsebeta1betaPlan331.bad5598 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan331.codes5598 Sparsebeta1betaPlan331.d5598
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan331.ok5598

theorem row4140 : (packedStencil 3 4140).NamedBank := by
  have cert := CompactRows.cover3_4140
  have equal : beta1betaModes.m4140.bad = Sparsebeta1betaPlan279.bad4140 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan279.codes4140 Sparsebeta1betaPlan279.d4140
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan279.ok4140

theorem row3249 : (packedStencil 3 3249).NamedBank := by
  have cert := CompactRows.cover3_3249
  have equal : beta1betaModes.m3249.bad = Sparsebeta1betaPlan220.bad3249 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan220.codes3249 Sparsebeta1betaPlan220.d3249
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan220.ok3249

theorem row5436 : (packedStencil 3 5436).NamedBank := by
  have cert := CompactRows.cover3_5436
  have equal : beta1betaModes.m5436.bad = Sparsebeta1betaPlan328.bad5436 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan328.codes5436 Sparsebeta1betaPlan328.d5436
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan328.ok5436

theorem row3978 : (packedStencil 3 3978).NamedBank := by
  have cert := CompactRows.cover3_3978
  have equal : beta1betaModes.m3978.bad = Sparsebeta1betaPlan276.bad3978 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan276.codes3978 Sparsebeta1betaPlan276.d3978
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan276.ok3978

theorem row4950 : (packedStencil 3 4950).NamedBank := by
  have cert := CompactRows.cover3_4950
  let rare : List ℕ := [11,27,43,59]
  have select : ∀ z : Fin (2^(packedStencil 3 4950).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 3 4950).kinds z.val.testBit ∉ rare := by decide +kernel
  have ordinary : SparsePlan.regularWords (packedStencil 3 4950).kinds rare beta1betaModes.m4950.bad =
      Sparsebeta1betaPlan295.bad4950 := by decide +kernel
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which
    · apply beta1betaClass4950S11.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass4950S11.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass4950S11.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass4950S11.extension
      rw [which]
      decide +kernel
  · exact ByClass.single (SparsePlan.regular_request Sparsebeta1betaPlan295.codes4950 Sparsebeta1betaPlan295.d4950
      (by decide +kernel) (by decide +kernel) ordinary Sparsebeta1betaPlan295.ok4950 (select z difficult))

theorem row3492 : (packedStencil 3 3492).NamedBank := by
  have cert := CompactRows.cover3_3492
  have equal : beta1betaModes.m3492.bad = Sparsebeta1betaPlan243.bad3492 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan243.codes3492 Sparsebeta1betaPlan243.d3492
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan243.ok3492

theorem row2034 : (packedStencil 3 2034).NamedBank := by
  have cert := CompactRows.cover3_2034
  have equal : beta1betaModes.m2034.bad = Sparsebeta1betaPlan110.bad2034 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan110.codes2034 Sparsebeta1betaPlan110.d2034
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan110.ok2034

theorem row5274 : (packedStencil 3 5274).NamedBank := by
  have cert := CompactRows.cover3_5274
  have equal : beta1betaModes.m5274.bad = Sparsebeta1betaPlan316.bad5274 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan316.codes5274 Sparsebeta1betaPlan316.d5274
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan316.ok5274

theorem row3816 : (packedStencil 3 3816).NamedBank := by
  have cert := CompactRows.cover3_3816
  let rare : List ℕ := [4,12,20,28]
  have select : ∀ z : Fin (2^(packedStencil 3 3816).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 3 3816).kinds z.val.testBit ∉ rare := by decide +kernel
  have ordinary : SparsePlan.regularWords (packedStencil 3 3816).kinds rare beta1betaModes.m3816.bad =
      Sparsebeta1betaPlan264.bad3816 := by decide +kernel
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which
    · apply beta1betaClass3816S4.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass3816S4.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass3816S4.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass3816S4.extension
      rw [which]
      decide +kernel
  · exact ByClass.single (SparsePlan.regular_request Sparsebeta1betaPlan264.codes3816 Sparsebeta1betaPlan264.d3816
      (by decide +kernel) (by decide +kernel) ordinary Sparsebeta1betaPlan264.ok3816 (select z difficult))

def codes : List ℕ := [2646,1188,5598,4140,3249,5436,3978,4950,3492,2034,5274,3816]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row2646
  · exact row1188
  · exact row5598
  · exact row4140
  · exact row3249
  · exact row5436
  · exact row3978
  · exact row4950
  · exact row3492
  · exact row2034
  · exact row5274
  · exact row3816

end Seven.GateCore.beta1betaCompactBank2
