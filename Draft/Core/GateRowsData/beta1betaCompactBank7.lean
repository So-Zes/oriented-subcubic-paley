module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan137
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan184
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan192
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan213
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan79
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan85
public import Draft.Core.GateRowsData.beta1betaClass1152S32
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read1
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read4
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank7

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row3096 : (packedStencil 3 3096).NamedBank := by
  have cert := CompactRows.cover3_3096
  have equal : beta1betaModes.m3096.bad = Sparsebeta1betaPlan192.bad3096 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan192.codes3096 Sparsebeta1betaPlan192.d3096
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan192.ok3096

theorem row2610 : (packedStencil 3 2610).NamedBank := by
  have cert := CompactRows.cover3_2610
  have equal : beta1betaModes.m2610.bad = Sparsebeta1betaPlan137.bad2610 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan137.codes2610 Sparsebeta1betaPlan137.d2610
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan137.ok2610

theorem row1152 : (packedStencil 3 1152).NamedBank := by
  have cert := CompactRows.cover3_1152
  let rare : List ℕ := [32,36,40,44]
  have select : ∀ z : Fin (2^(packedStencil 3 1152).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 3 1152).kinds z.val.testBit ∉ rare := by decide +kernel
  have ordinary : SparsePlan.regularWords (packedStencil 3 1152).kinds rare beta1betaModes.m1152.bad =
      Sparsebeta1betaPlan79.bad1152 := by decide +kernel
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which
    · apply beta1betaClass1152S32.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass1152S32.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass1152S32.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass1152S32.extension
      rw [which]
      decide +kernel
  · exact ByClass.single (SparsePlan.regular_request Sparsebeta1betaPlan79.codes1152 Sparsebeta1betaPlan79.d1152
      (by decide +kernel) (by decide +kernel) ordinary Sparsebeta1betaPlan79.ok1152 (select z difficult))

theorem row5148 : (packedStencil 3 5148).NamedBank := by
  have cert := CompactRows.cover3_5148
  exact SparsePlan.bank_fixed cert 101 (by decide +kernel) (by decide +kernel)

theorem row3690 : (packedStencil 3 3690).NamedBank := by
  have cert := CompactRows.cover3_3690
  exact SparsePlan.bank_fixed cert 101 (by decide +kernel) (by decide +kernel)

theorem row4662 : (packedStencil 3 4662).NamedBank := by
  have cert := CompactRows.cover3_4662
  exact SparsePlan.bank_fixed cert 227 (by decide +kernel) (by decide +kernel)

theorem row3204 : (packedStencil 3 3204).NamedBank := by
  have cert := CompactRows.cover3_3204
  have equal : beta1betaModes.m3204.bad = Sparsebeta1betaPlan213.bad3204 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan213.codes3204 Sparsebeta1betaPlan213.d3204
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan213.ok3204

theorem row1746 : (packedStencil 3 1746).NamedBank := by
  have cert := CompactRows.cover3_1746
  exact SparsePlan.bank_fixed cert 237 (by decide +kernel) (by decide +kernel)

theorem row2718 : (packedStencil 3 2718).NamedBank := by
  have cert := CompactRows.cover3_2718
  exact SparsePlan.bank_fixed cert 193 (by decide +kernel) (by decide +kernel)

theorem row1260 : (packedStencil 3 1260).NamedBank := by
  have cert := CompactRows.cover3_1260
  have equal : beta1betaModes.m1260.bad = Sparsebeta1betaPlan85.bad1260 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan85.codes1260 Sparsebeta1betaPlan85.d1260
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan85.ok1260

theorem row4500 : (packedStencil 3 4500).NamedBank := by
  have cert := CompactRows.cover3_4500
  exact SparsePlan.bank_fixed cert 227 (by decide +kernel) (by decide +kernel)

theorem row3042 : (packedStencil 3 3042).NamedBank := by
  have cert := CompactRows.cover3_3042
  have equal : beta1betaModes.m3042.bad = Sparsebeta1betaPlan184.bad3042 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan184.codes3042 Sparsebeta1betaPlan184.d3042
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan184.ok3042

def codes : List ℕ := [3096,2610,1152,5148,3690,4662,3204,1746,2718,1260,4500,3042]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row3096
  · exact row2610
  · exact row1152
  · exact row5148
  · exact row3690
  · exact row4662
  · exact row3204
  · exact row1746
  · exact row2718
  · exact row1260
  · exact row4500
  · exact row3042

end Seven.GateCore.beta1betaCompactBank7
