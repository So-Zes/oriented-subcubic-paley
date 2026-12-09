module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan112
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan113
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan117
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan12
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan2
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan36
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan4
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan49
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan50
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan54
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan93
public import Draft.Core.GateRowsData.beta1betaModesPart3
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

namespace Seven.GateCore.beta1betaCompactBank47

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1492 : (packedStencil 3 1492).NamedBank := by
  have cert := CompactRows.cover3_1492
  have equal : beta1betaModes.m1492.bad = Sparsebeta1betaPlan93.bad1492 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan93.codes1492 Sparsebeta1betaPlan93.d1492
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan93.ok1492

theorem row2464 : (packedStencil 3 2464).NamedBank := by
  have cert := CompactRows.cover3_2464
  have equal : beta1betaModes.m2464.bad = Sparsebeta1betaPlan117.bad2464 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan117.codes2464 Sparsebeta1betaPlan117.d2464
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan117.ok2464

theorem row1006 : (packedStencil 3 1006).NamedBank := by
  have cert := CompactRows.cover3_1006
  have equal : beta1betaModes.m1006.bad = Sparsebeta1betaPlan54.bad1006 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan54.codes1006 Sparsebeta1betaPlan54.d1006
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan54.ok1006

theorem row520 : (packedStencil 3 520).NamedBank := by
  have cert := CompactRows.cover3_520
  have equal : beta1betaModes.m520.bad = Sparsebeta1betaPlan36.bad520 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan36.codes520 Sparsebeta1betaPlan36.d520
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan36.ok520

theorem row2302 : (packedStencil 3 2302).NamedBank := by
  have cert := CompactRows.cover3_2302
  have equal : beta1betaModes.m2302.bad = Sparsebeta1betaPlan113.bad2302 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan113.codes2302 Sparsebeta1betaPlan113.d2302
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan113.ok2302

theorem row844 : (packedStencil 3 844).NamedBank := by
  have cert := CompactRows.cover3_844
  have equal : beta1betaModes.m844.bad = Sparsebeta1betaPlan50.bad844 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan50.codes844 Sparsebeta1betaPlan50.d844
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan50.ok844

theorem row358 : (packedStencil 3 358).NamedBank := by
  have cert := CompactRows.cover3_358
  have equal : beta1betaModes.m358.bad = Sparsebeta1betaPlan12.bad358 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan12.codes358 Sparsebeta1betaPlan12.d358
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan12.ok358

theorem row196 : (packedStencil 3 196).NamedBank := by
  have cert := CompactRows.cover3_196
  have equal : beta1betaModes.m196.bad = Sparsebeta1betaPlan2.bad196 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan2.codes196 Sparsebeta1betaPlan2.d196
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan2.ok196

theorem row2248 : (packedStencil 3 2248).NamedBank := by
  have cert := CompactRows.cover3_2248
  have equal : beta1betaModes.m2248.bad = Sparsebeta1betaPlan112.bad2248 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan112.codes2248 Sparsebeta1betaPlan112.d2248
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan112.ok2248

theorem row790 : (packedStencil 3 790).NamedBank := by
  have cert := CompactRows.cover3_790
  have equal : beta1betaModes.m790.bad = Sparsebeta1betaPlan49.bad790 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan49.codes790 Sparsebeta1betaPlan49.d790
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan49.ok790

theorem row304 : (packedStencil 3 304).NamedBank := by
  have cert := CompactRows.cover3_304
  have equal : beta1betaModes.m304.bad = Sparsebeta1betaPlan4.bad304 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan4.codes304 Sparsebeta1betaPlan4.d304
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan4.ok304

theorem row142 : (packedStencil 3 142).NamedBank := by
  have cert := CompactRows.cover3_142
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

def codes : List ℕ := [1492,2464,1006,520,2302,844,358,196,2248,790,304,142]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1492
  · exact row2464
  · exact row1006
  · exact row520
  · exact row2302
  · exact row844
  · exact row358
  · exact row196
  · exact row2248
  · exact row790
  · exact row304
  · exact row142

end Seven.GateCore.beta1betaCompactBank47
