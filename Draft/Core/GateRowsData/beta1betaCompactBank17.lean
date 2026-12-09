module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan176
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan205
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan24
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan249
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan281
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan3
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan301
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan51
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan83
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan98
public import Draft.Core.GateRowsData.beta1betaClass1236S39
public import Draft.Core.GateRowsData.beta1betaClass1722S0
public import Draft.Core.GateRowsData.beta1betaClass3180S33
public import Draft.Core.GateRowsData.beta1betaClass3666S7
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

namespace Seven.GateCore.beta1betaCompactBank17

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row876 : (packedStencil 3 876).NamedBank := by
  have cert := CompactRows.cover3_876
  have equal : beta1betaModes.m876.bad = Sparsebeta1betaPlan51.bad876 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan51.codes876 Sparsebeta1betaPlan51.d876
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan51.ok876

theorem row390 : (packedStencil 3 390).NamedBank := by
  have cert := CompactRows.cover3_390
  have equal : beta1betaModes.m390.bad = Sparsebeta1betaPlan24.bad390 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan24.codes390 Sparsebeta1betaPlan24.d390
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan24.ok390

theorem row228 : (packedStencil 3 228).NamedBank := by
  have cert := CompactRows.cover3_228
  have equal : beta1betaModes.m228.bad = Sparsebeta1betaPlan3.bad228 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan3.codes228 Sparsebeta1betaPlan3.d228
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan3.ok228

theorem row5124 : (packedStencil 3 5124).NamedBank := by
  have cert := CompactRows.cover3_5124
  have equal : beta1betaModes.m5124.bad = Sparsebeta1betaPlan301.bad5124 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan301.codes5124 Sparsebeta1betaPlan301.d5124
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan301.ok5124

theorem row3666 : (packedStencil 3 3666).NamedBank := by
  have cert := CompactRows.cover3_3666
  let rare : List ℕ := [7,15,23,31]
  have select : ∀ z : Fin (2^(packedStencil 3 3666).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 3 3666).kinds z.val.testBit ∉ rare := by decide +kernel
  have ordinary : SparsePlan.regularWords (packedStencil 3 3666).kinds rare beta1betaModes.m3666.bad =
      Sparsebeta1betaPlan249.bad3666 := by decide +kernel
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which
    · apply beta1betaClass3666S7.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass3666S7.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass3666S7.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass3666S7.extension
      rw [which]
      decide +kernel
  · exact ByClass.single (SparsePlan.regular_request Sparsebeta1betaPlan249.codes3666 Sparsebeta1betaPlan249.d3666
      (by decide +kernel) (by decide +kernel) ordinary Sparsebeta1betaPlan249.ok3666 (select z difficult))

theorem row4638 : (packedStencil 3 4638).NamedBank := by
  have cert := CompactRows.cover3_4638
  exact SparsePlan.bank_fixed cert 135 (by decide +kernel) (by decide +kernel)

theorem row3180 : (packedStencil 3 3180).NamedBank := by
  have cert := CompactRows.cover3_3180
  let rare : List ℕ := [33,41]
  have select : ∀ z : Fin (2^(packedStencil 3 3180).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 3 3180).kinds z.val.testBit ∉ rare := by decide +kernel
  have ordinary : SparsePlan.regularWords (packedStencil 3 3180).kinds rare beta1betaModes.m3180.bad =
      Sparsebeta1betaPlan205.bad3180 := by decide +kernel
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which
    · apply beta1betaClass3180S33.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass3180S33.extension
      rw [which]
      decide +kernel
  · exact ByClass.single (SparsePlan.regular_request Sparsebeta1betaPlan205.codes3180 Sparsebeta1betaPlan205.d3180
      (by decide +kernel) (by decide +kernel) ordinary Sparsebeta1betaPlan205.ok3180 (select z difficult))

theorem row1722 : (packedStencil 3 1722).NamedBank := by
  have cert := CompactRows.cover3_1722
  let rare : List ℕ := [0,8,32,40]
  have select : ∀ z : Fin (2^(packedStencil 3 1722).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 3 1722).kinds z.val.testBit ∉ rare := by decide +kernel
  have ordinary : SparsePlan.regularWords (packedStencil 3 1722).kinds rare beta1betaModes.m1722.bad =
      Sparsebeta1betaPlan98.bad1722 := by decide +kernel
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which
    · apply beta1betaClass1722S0.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass1722S0.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass1722S0.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass1722S0.extension
      rw [which]
      decide +kernel
  · exact ByClass.single (SparsePlan.regular_request Sparsebeta1betaPlan98.codes1722 Sparsebeta1betaPlan98.d1722
      (by decide +kernel) (by decide +kernel) ordinary Sparsebeta1betaPlan98.ok1722 (select z difficult))

theorem row2694 : (packedStencil 3 2694).NamedBank := by
  have cert := CompactRows.cover3_2694
  exact SparsePlan.bank_fixed cert 193 (by decide +kernel) (by decide +kernel)

theorem row1236 : (packedStencil 3 1236).NamedBank := by
  have cert := CompactRows.cover3_1236
  let rare : List ℕ := [39,47,55,63]
  have select : ∀ z : Fin (2^(packedStencil 3 1236).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 3 1236).kinds z.val.testBit ∉ rare := by decide +kernel
  have ordinary : SparsePlan.regularWords (packedStencil 3 1236).kinds rare beta1betaModes.m1236.bad =
      Sparsebeta1betaPlan83.bad1236 := by decide +kernel
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which
    · apply beta1betaClass1236S39.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass1236S39.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass1236S39.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass1236S39.extension
      rw [which]
      decide +kernel
  · exact ByClass.single (SparsePlan.regular_request Sparsebeta1betaPlan83.codes1236 Sparsebeta1betaPlan83.d1236
      (by decide +kernel) (by decide +kernel) ordinary Sparsebeta1betaPlan83.ok1236 (select z difficult))

theorem row4476 : (packedStencil 3 4476).NamedBank := by
  have cert := CompactRows.cover3_4476
  have equal : beta1betaModes.m4476.bad = Sparsebeta1betaPlan281.bad4476 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan281.codes4476 Sparsebeta1betaPlan281.d4476
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan281.ok4476

theorem row3018 : (packedStencil 3 3018).NamedBank := by
  have cert := CompactRows.cover3_3018
  have equal : beta1betaModes.m3018.bad = Sparsebeta1betaPlan176.bad3018 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan176.codes3018 Sparsebeta1betaPlan176.d3018
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan176.ok3018

def codes : List ℕ := [876,390,228,5124,3666,4638,3180,1722,2694,1236,4476,3018]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row876
  · exact row390
  · exact row228
  · exact row5124
  · exact row3666
  · exact row4638
  · exact row3180
  · exact row1722
  · exact row2694
  · exact row1236
  · exact row4476
  · exact row3018

end Seven.GateCore.beta1betaCompactBank17
