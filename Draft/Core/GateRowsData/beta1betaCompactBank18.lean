module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan115
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan118
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan124
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan163
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan28
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan40
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan55
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan63
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan94
public import Draft.Core.GateRowsData.beta1betaClass1074S85
public import Draft.Core.GateRowsData.beta1betaClass1506S1
public import Draft.Core.GateRowsData.beta1betaClass588S16
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read1
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read1
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank18

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1560 : (packedStencil 3 1560).NamedBank := by
  have cert := CompactRows.cover3_1560
  exact SparsePlan.bank_fixed cert 45 (by decide +kernel) (by decide +kernel)

theorem row2532 : (packedStencil 3 2532).NamedBank := by
  have cert := CompactRows.cover3_2532
  have equal : beta1betaModes.m2532.bad = Sparsebeta1betaPlan124.bad2532 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan124.codes2532 Sparsebeta1betaPlan124.d2532
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan124.ok2532

theorem row1074 : (packedStencil 3 1074).NamedBank := by
  have cert := CompactRows.cover3_1074
  let rare : List ℕ := [85,93]
  have select : ∀ z : Fin (2^(packedStencil 3 1074).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 3 1074).kinds z.val.testBit ∉ rare := by decide +kernel
  have ordinary : SparsePlan.regularWords (packedStencil 3 1074).kinds rare beta1betaModes.m1074.bad =
      Sparsebeta1betaPlan63.bad1074 := by decide +kernel
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which
    · apply beta1betaClass1074S85.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass1074S85.extension
      rw [which]
      decide +kernel
  · exact ByClass.single (SparsePlan.regular_request Sparsebeta1betaPlan63.codes1074 Sparsebeta1betaPlan63.d1074
      (by decide +kernel) (by decide +kernel) ordinary Sparsebeta1betaPlan63.ok1074 (select z difficult))

theorem row588 : (packedStencil 3 588).NamedBank := by
  have cert := CompactRows.cover3_588
  let rare : List ℕ := [16,24,48,56]
  have select : ∀ z : Fin (2^(packedStencil 3 588).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 3 588).kinds z.val.testBit ∉ rare := by decide +kernel
  have ordinary : SparsePlan.regularWords (packedStencil 3 588).kinds rare beta1betaModes.m588.bad =
      Sparsebeta1betaPlan40.bad588 := by decide +kernel
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which
    · apply beta1betaClass588S16.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass588S16.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass588S16.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass588S16.extension
      rw [which]
      decide +kernel
  · exact ByClass.single (SparsePlan.regular_request Sparsebeta1betaPlan40.codes588 Sparsebeta1betaPlan40.d588
      (by decide +kernel) (by decide +kernel) ordinary Sparsebeta1betaPlan40.ok588 (select z difficult))

theorem row2370 : (packedStencil 3 2370).NamedBank := by
  have cert := CompactRows.cover3_2370
  have equal : beta1betaModes.m2370.bad = Sparsebeta1betaPlan115.bad2370 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan115.codes2370 Sparsebeta1betaPlan115.d2370
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan115.ok2370

theorem row912 : (packedStencil 3 912).NamedBank := by
  have cert := CompactRows.cover3_912
  exact SparsePlan.bank_fixed cert 135 (by decide +kernel) (by decide +kernel)

theorem row426 : (packedStencil 3 426).NamedBank := by
  have cert := CompactRows.cover3_426
  have equal : beta1betaModes.m426.bad = Sparsebeta1betaPlan28.bad426 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan28.codes426 Sparsebeta1betaPlan28.d426
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan28.ok426

theorem row4422 : (packedStencil 3 4422).NamedBank := by
  have cert := CompactRows.cover3_4422
  exact SparsePlan.bank_fixed cert 227 (by decide +kernel) (by decide +kernel)

theorem row2964 : (packedStencil 3 2964).NamedBank := by
  have cert := CompactRows.cover3_2964
  have equal : beta1betaModes.m2964.bad = Sparsebeta1betaPlan163.bad2964 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan163.codes2964 Sparsebeta1betaPlan163.d2964
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan163.ok2964

theorem row1506 : (packedStencil 3 1506).NamedBank := by
  have cert := CompactRows.cover3_1506
  let rare : List ℕ := [1,9,33,41]
  have select : ∀ z : Fin (2^(packedStencil 3 1506).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 3 1506).kinds z.val.testBit ∉ rare := by decide +kernel
  have ordinary : SparsePlan.regularWords (packedStencil 3 1506).kinds rare beta1betaModes.m1506.bad =
      Sparsebeta1betaPlan94.bad1506 := by decide +kernel
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which
    · apply beta1betaClass1506S1.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass1506S1.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass1506S1.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass1506S1.extension
      rw [which]
      decide +kernel
  · exact ByClass.single (SparsePlan.regular_request Sparsebeta1betaPlan94.codes1506 Sparsebeta1betaPlan94.d1506
      (by decide +kernel) (by decide +kernel) ordinary Sparsebeta1betaPlan94.ok1506 (select z difficult))

theorem row2478 : (packedStencil 3 2478).NamedBank := by
  have cert := CompactRows.cover3_2478
  have equal : beta1betaModes.m2478.bad = Sparsebeta1betaPlan118.bad2478 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan118.codes2478 Sparsebeta1betaPlan118.d2478
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan118.ok2478

theorem row1020 : (packedStencil 3 1020).NamedBank := by
  have cert := CompactRows.cover3_1020
  have equal : beta1betaModes.m1020.bad = Sparsebeta1betaPlan55.bad1020 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan55.codes1020 Sparsebeta1betaPlan55.d1020
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan55.ok1020

def codes : List ℕ := [1560,2532,1074,588,2370,912,426,4422,2964,1506,2478,1020]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1560
  · exact row2532
  · exact row1074
  · exact row588
  · exact row2370
  · exact row912
  · exact row426
  · exact row4422
  · exact row2964
  · exact row1506
  · exact row2478
  · exact row1020

end Seven.GateCore.beta1betaCompactBank18
