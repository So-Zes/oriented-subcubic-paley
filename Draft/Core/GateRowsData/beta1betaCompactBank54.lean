module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan113
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan116
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan117
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan14
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan36
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan50
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan54
public import Draft.Core.GateRowsData.beta1betaClass524S25
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read1
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read1
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank54

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2468 : (packedStencil 3 2468).NamedBank := by
  have cert := CompactRows.cover3_2468
  have equal : beta1betaModes.m2468.bad = Sparsebeta1betaPlan117.bad2468 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan117.codes2468 Sparsebeta1betaPlan117.d2468
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan117.ok2468

theorem row1010 : (packedStencil 3 1010).NamedBank := by
  have cert := CompactRows.cover3_1010
  have equal : beta1betaModes.m1010.bad = Sparsebeta1betaPlan54.bad1010 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan54.codes1010 Sparsebeta1betaPlan54.d1010
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan54.ok1010

theorem row524 : (packedStencil 3 524).NamedBank := by
  have cert := CompactRows.cover3_524
  let rare : List ℕ := [25,29,57,61]
  have select : ∀ z : Fin (2^(packedStencil 3 524).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 3 524).kinds z.val.testBit ∉ rare := by decide +kernel
  have ordinary : SparsePlan.regularWords (packedStencil 3 524).kinds rare beta1betaModes.m524.bad =
      Sparsebeta1betaPlan36.bad524 := by decide +kernel
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which
    · apply beta1betaClass524S25.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass524S25.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass524S25.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass524S25.extension
      rw [which]
      decide +kernel
  · exact ByClass.single (SparsePlan.regular_request Sparsebeta1betaPlan36.codes524 Sparsebeta1betaPlan36.d524
      (by decide +kernel) (by decide +kernel) ordinary Sparsebeta1betaPlan36.ok524 (select z difficult))

theorem row2306 : (packedStencil 3 2306).NamedBank := by
  have cert := CompactRows.cover3_2306
  have equal : beta1betaModes.m2306.bad = Sparsebeta1betaPlan113.bad2306 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan113.codes2306 Sparsebeta1betaPlan113.d2306
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan113.ok2306

theorem row848 : (packedStencil 3 848).NamedBank := by
  have cert := CompactRows.cover3_848
  have equal : beta1betaModes.m848.bad = Sparsebeta1betaPlan50.bad848 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan50.codes848 Sparsebeta1betaPlan50.d848
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan50.ok848

theorem row362 : (packedStencil 3 362).NamedBank := by
  have cert := CompactRows.cover3_362
  have equal : beta1betaModes.m362.bad = Sparsebeta1betaPlan14.bad362 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan14.codes362 Sparsebeta1betaPlan14.d362
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan14.ok362

theorem row200 : (packedStencil 3 200).NamedBank := by
  have cert := CompactRows.cover3_200
  exact SparsePlan.bank_fixed cert 13 (by decide +kernel) (by decide +kernel)

theorem row2252 : (packedStencil 3 2252).NamedBank := by
  have cert := CompactRows.cover3_2252
  exact Stencil.NamedBank.empty cert

theorem row794 : (packedStencil 3 794).NamedBank := by
  have cert := CompactRows.cover3_794
  exact SparsePlan.bank_fixed cert 227 (by decide +kernel) (by decide +kernel)

theorem row308 : (packedStencil 3 308).NamedBank := by
  have cert := CompactRows.cover3_308
  exact SparsePlan.bank_fixed cert 101 (by decide +kernel) (by decide +kernel)

theorem row146 : (packedStencil 3 146).NamedBank := by
  have cert := CompactRows.cover3_146
  exact Stencil.NamedBank.empty cert

theorem row2450 : (packedStencil 3 2450).NamedBank := by
  have cert := CompactRows.cover3_2450
  have equal : beta1betaModes.m2450.bad = Sparsebeta1betaPlan116.bad2450 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan116.codes2450 Sparsebeta1betaPlan116.d2450
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan116.ok2450

def codes : List ℕ := [2468,1010,524,2306,848,362,200,2252,794,308,146,2450]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row2468
  · exact row1010
  · exact row524
  · exact row2306
  · exact row848
  · exact row362
  · exact row200
  · exact row2252
  · exact row794
  · exact row308
  · exact row146
  · exact row2450

end Seven.GateCore.beta1betaCompactBank54
