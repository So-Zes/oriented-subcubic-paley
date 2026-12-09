module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan1
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan114
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan19
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan233
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan267
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan319
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan37
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan5
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan51
public import Draft.Core.GateRowsData.beta1betaClass534S23
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read1
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read4
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read1
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank19

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row534 : (packedStencil 3 534).NamedBank := by
  have cert := CompactRows.cover3_534
  let rare : List ℕ := [23,31,55,63]
  have select : ∀ z : Fin (2^(packedStencil 3 534).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 3 534).kinds z.val.testBit ∉ rare := by decide +kernel
  have ordinary : SparsePlan.regularWords (packedStencil 3 534).kinds rare beta1betaModes.m534.bad =
      Sparsebeta1betaPlan37.bad534 := by decide +kernel
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which
    · apply beta1betaClass534S23.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass534S23.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass534S23.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass534S23.extension
      rw [which]
      decide +kernel
  · exact ByClass.single (SparsePlan.regular_request Sparsebeta1betaPlan37.codes534 Sparsebeta1betaPlan37.d534
      (by decide +kernel) (by decide +kernel) ordinary Sparsebeta1betaPlan37.ok534 (select z difficult))

theorem row2316 : (packedStencil 3 2316).NamedBank := by
  have cert := CompactRows.cover3_2316
  have equal : beta1betaModes.m2316.bad = Sparsebeta1betaPlan114.bad2316 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan114.codes2316 Sparsebeta1betaPlan114.d2316
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan114.ok2316

theorem row858 : (packedStencil 3 858).NamedBank := by
  have cert := CompactRows.cover3_858
  have equal : beta1betaModes.m858.bad = Sparsebeta1betaPlan51.bad858 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan51.codes858 Sparsebeta1betaPlan51.d858
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan51.ok858

theorem row372 : (packedStencil 3 372).NamedBank := by
  have cert := CompactRows.cover3_372
  have equal : beta1betaModes.m372.bad = Sparsebeta1betaPlan19.bad372 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan19.codes372 Sparsebeta1betaPlan19.d372
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan19.ok372

theorem row210 : (packedStencil 3 210).NamedBank := by
  have cert := CompactRows.cover3_210
  exact SparsePlan.bank_fixed cert 13 (by decide +kernel) (by decide +kernel)

theorem row2262 : (packedStencil 3 2262).NamedBank := by
  have cert := CompactRows.cover3_2262
  exact SparsePlan.bank_fixed cert 135 (by decide +kernel) (by decide +kernel)

theorem row804 : (packedStencil 3 804).NamedBank := by
  have cert := CompactRows.cover3_804
  exact SparsePlan.bank_fixed cert 135 (by decide +kernel) (by decide +kernel)

theorem row318 : (packedStencil 3 318).NamedBank := by
  have cert := CompactRows.cover3_318
  have equal : beta1betaModes.m318.bad = Sparsebeta1betaPlan5.bad318 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan5.codes318 Sparsebeta1betaPlan5.d318
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan5.ok318

theorem row156 : (packedStencil 3 156).NamedBank := by
  have cert := CompactRows.cover3_156
  have equal : beta1betaModes.m156.bad = Sparsebeta1betaPlan1.bad156 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan1.codes156 Sparsebeta1betaPlan1.d156
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan1.ok156

theorem row5352 : (packedStencil 3 5352).NamedBank := by
  have cert := CompactRows.cover3_5352
  have equal : beta1betaModes.m5352.bad = Sparsebeta1betaPlan319.bad5352 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan319.codes5352 Sparsebeta1betaPlan319.d5352
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan319.ok5352

theorem row3894 : (packedStencil 3 3894).NamedBank := by
  have cert := CompactRows.cover3_3894
  have equal : beta1betaModes.m3894.bad = Sparsebeta1betaPlan267.bad3894 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan267.codes3894 Sparsebeta1betaPlan267.d3894
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan267.ok3894

theorem row3408 : (packedStencil 3 3408).NamedBank := by
  have cert := CompactRows.cover3_3408
  have equal : beta1betaModes.m3408.bad = Sparsebeta1betaPlan233.bad3408 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan233.codes3408 Sparsebeta1betaPlan233.d3408
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan233.ok3408

def codes : List ℕ := [534,2316,858,372,210,2262,804,318,156,5352,3894,3408]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row534
  · exact row2316
  · exact row858
  · exact row372
  · exact row210
  · exact row2262
  · exact row804
  · exact row318
  · exact row156
  · exact row5352
  · exact row3894
  · exact row3408

end Seven.GateCore.beta1betaCompactBank19
