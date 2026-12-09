module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan1
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan112
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan113
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan117
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan153
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan2
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan36
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan4
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan49
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan54
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan93
public import Draft.Core.GateRowsData.beta1betaClass1480S0
public import Draft.Core.GateRowsData.beta1betaClass508S13
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read1
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read1
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank44

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row202 : (packedStencil 3 202).NamedBank := by
  have cert := CompactRows.cover3_202
  have equal : beta1betaModes.m202.bad = Sparsebeta1betaPlan2.bad202 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan2.codes202 Sparsebeta1betaPlan2.d202
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan2.ok202

theorem row2254 : (packedStencil 3 2254).NamedBank := by
  have cert := CompactRows.cover3_2254
  have equal : beta1betaModes.m2254.bad = Sparsebeta1betaPlan112.bad2254 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan112.codes2254 Sparsebeta1betaPlan112.d2254
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan112.ok2254

theorem row796 : (packedStencil 3 796).NamedBank := by
  have cert := CompactRows.cover3_796
  have equal : beta1betaModes.m796.bad = Sparsebeta1betaPlan49.bad796 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan49.codes796 Sparsebeta1betaPlan49.d796
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan49.ok796

theorem row310 : (packedStencil 3 310).NamedBank := by
  have cert := CompactRows.cover3_310
  have equal : beta1betaModes.m310.bad = Sparsebeta1betaPlan4.bad310 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan4.codes310 Sparsebeta1betaPlan4.d310
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan4.ok310

theorem row148 : (packedStencil 3 148).NamedBank := by
  have cert := CompactRows.cover3_148
  have equal : beta1betaModes.m148.bad = Sparsebeta1betaPlan1.bad148 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan1.codes148 Sparsebeta1betaPlan1.d148
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan1.ok148

theorem row4396 : (packedStencil 3 4396).NamedBank := by
  have cert := CompactRows.cover3_4396
  exact SparsePlan.bank_fixed cert 227 (by decide +kernel) (by decide +kernel)

theorem row2938 : (packedStencil 3 2938).NamedBank := by
  have cert := CompactRows.cover3_2938
  have equal : beta1betaModes.m2938.bad = Sparsebeta1betaPlan153.bad2938 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan153.codes2938 Sparsebeta1betaPlan153.d2938
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan153.ok2938

theorem row1480 : (packedStencil 3 1480).NamedBank := by
  have cert := CompactRows.cover3_1480
  let rare : List ℕ := [0,16,32,48]
  have select : ∀ z : Fin (2^(packedStencil 3 1480).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 3 1480).kinds z.val.testBit ∉ rare := by decide +kernel
  have ordinary : SparsePlan.regularWords (packedStencil 3 1480).kinds rare beta1betaModes.m1480.bad =
      Sparsebeta1betaPlan93.bad1480 := by decide +kernel
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which
    · apply beta1betaClass1480S0.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass1480S0.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass1480S0.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass1480S0.extension
      rw [which]
      decide +kernel
  · exact ByClass.single (SparsePlan.regular_request Sparsebeta1betaPlan93.codes1480 Sparsebeta1betaPlan93.d1480
      (by decide +kernel) (by decide +kernel) ordinary Sparsebeta1betaPlan93.ok1480 (select z difficult))

theorem row2452 : (packedStencil 3 2452).NamedBank := by
  have cert := CompactRows.cover3_2452
  have equal : beta1betaModes.m2452.bad = Sparsebeta1betaPlan117.bad2452 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan117.codes2452 Sparsebeta1betaPlan117.d2452
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan117.ok2452

theorem row994 : (packedStencil 3 994).NamedBank := by
  have cert := CompactRows.cover3_994
  have equal : beta1betaModes.m994.bad = Sparsebeta1betaPlan54.bad994 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan54.codes994 Sparsebeta1betaPlan54.d994
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan54.ok994

theorem row508 : (packedStencil 3 508).NamedBank := by
  have cert := CompactRows.cover3_508
  let rare : List ℕ := [13,29,45,61]
  have select : ∀ z : Fin (2^(packedStencil 3 508).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 3 508).kinds z.val.testBit ∉ rare := by decide +kernel
  have ordinary : SparsePlan.regularWords (packedStencil 3 508).kinds rare beta1betaModes.m508.bad =
      Sparsebeta1betaPlan36.bad508 := by decide +kernel
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which
    · apply beta1betaClass508S13.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass508S13.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass508S13.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass508S13.extension
      rw [which]
      decide +kernel
  · exact ByClass.single (SparsePlan.regular_request Sparsebeta1betaPlan36.codes508 Sparsebeta1betaPlan36.d508
      (by decide +kernel) (by decide +kernel) ordinary Sparsebeta1betaPlan36.ok508 (select z difficult))

theorem row2290 : (packedStencil 3 2290).NamedBank := by
  have cert := CompactRows.cover3_2290
  have equal : beta1betaModes.m2290.bad = Sparsebeta1betaPlan113.bad2290 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan113.codes2290 Sparsebeta1betaPlan113.d2290
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan113.ok2290

def codes : List ℕ := [202,2254,796,310,148,4396,2938,1480,2452,994,508,2290]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row202
  · exact row2254
  · exact row796
  · exact row310
  · exact row148
  · exact row4396
  · exact row2938
  · exact row1480
  · exact row2452
  · exact row994
  · exact row508
  · exact row2290

end Seven.GateCore.beta1betaCompactBank44
