module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.BetaScalarReading3
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan136
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan144
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan159
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan191
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan253
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan283
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan305
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan78
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan88
public import Draft.Core.GateRowsData.beta1betaClass5142S55
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read1
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read4
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank14

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2766 : (packedStencil 3 2766).NamedBank := by
  have cert := CompactRows.cover3_2766
  have equal : beta1betaModes.m2766.bad = Sparsebeta1betaPlan144.bad2766 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan144.codes2766 Sparsebeta1betaPlan144.d2766
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan144.ok2766

theorem row1308 : (packedStencil 3 1308).NamedBank := by
  have cert := CompactRows.cover3_1308
  have equal : beta1betaModes.m1308.bad = Sparsebeta1betaPlan88.bad1308 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan88.codes1308 Sparsebeta1betaPlan88.d1308
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan88.ok1308

theorem row4548 : (packedStencil 3 4548).NamedBank := by
  have cert := CompactRows.cover3_4548
  have equal : beta1betaModes.m4548.bad = Sparsebeta1betaPlan283.bad4548 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan283.codes4548 Sparsebeta1betaPlan283.d4548
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan283.ok4548

theorem row3090 : (packedStencil 3 3090).NamedBank := by
  have cert := CompactRows.cover3_3090
  have equal : beta1betaModes.m3090.bad = Sparsebeta1betaPlan191.bad3090 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan191.codes3090 Sparsebeta1betaPlan191.d3090
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan191.ok3090

theorem row1632 : (packedStencil 3 1632).NamedBank := by
  have cert := CompactRows.cover3_1632
  exact SparsePlan.bank_fixed cert 45 (by decide +kernel) (by decide +kernel)

theorem row2604 : (packedStencil 3 2604).NamedBank := by
  have cert := CompactRows.cover3_2604
  have equal : beta1betaModes.m2604.bad = Sparsebeta1betaPlan136.bad2604 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan136.codes2604 Sparsebeta1betaPlan136.d2604
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan136.ok2604

theorem row1146 : (packedStencil 3 1146).NamedBank := by
  have cert := CompactRows.cover3_1146
  have equal : beta1betaModes.m1146.bad = Sparsebeta1betaPlan78.bad1146 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan78.codes1146 Sparsebeta1betaPlan78.d1146
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan78.ok1146

theorem row2955 : (packedStencil 3 2955).NamedBank := by
  have cert := CompactRows.cover3_2955
  have equal : beta1betaModes.m2955.bad = Sparsebeta1betaPlan159.bad2955 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan159.codes2955 Sparsebeta1betaPlan159.d2955
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan159.ok2955

theorem row5142 : (packedStencil 3 5142).NamedBank := by
  have cert := CompactRows.cover3_5142
  let rare : List ℕ := [55,119]
  have select : ∀ z : Fin (2^(packedStencil 3 5142).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 3 5142).kinds z.val.testBit ∉ rare := by decide +kernel
  have ordinary : SparsePlan.regularWords (packedStencil 3 5142).kinds rare beta1betaModes.m5142.bad =
      Sparsebeta1betaPlan305.bad5142 := by decide +kernel
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which
    · apply beta1betaClass5142S55.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass5142S55.extension
      rw [which]
      decide +kernel
  · exact ByClass.single (SparsePlan.regular_request Sparsebeta1betaPlan305.codes5142 Sparsebeta1betaPlan305.d5142
      (by decide +kernel) (by decide +kernel) ordinary Sparsebeta1betaPlan305.ok5142 (select z difficult))

theorem row3684 : (packedStencil 3 3684).NamedBank := by
  have cert := CompactRows.cover3_3684
  have equal : beta1betaModes.m3684.bad = Sparsebeta1betaPlan253.bad3684 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan253.codes3684 Sparsebeta1betaPlan253.d3684
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan253.ok3684

theorem row2469 : (packedStencil 3 2469).NamedBank := by
  have cert := CompactRows.cover3_2469
  exact SparsePlan.bank_fixed cert 161 (by decide +kernel) (by decide +kernel)

theorem row4656 : (packedStencil 3 4656).NamedBank := by
  have cert := CompactRows.cover3_4656
  exact SparsePlan.bank_fixed cert 237 (by decide +kernel) (by decide +kernel)

def codes : List ℕ := [2766,1308,4548,3090,1632,2604,1146,2955,5142,3684,2469,4656]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row2766
  · exact row1308
  · exact row4548
  · exact row3090
  · exact row1632
  · exact row2604
  · exact row1146
  · exact row2955
  · exact row5142
  · exact row3684
  · exact row2469
  · exact row4656

end Seven.GateCore.beta1betaCompactBank14
