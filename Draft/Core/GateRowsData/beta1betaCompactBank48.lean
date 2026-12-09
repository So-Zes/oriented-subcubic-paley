module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan111
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan112
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan116
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan152
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan279
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan48
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan50
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan54
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan7
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan93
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

namespace Seven.GateCore.beta1betaCompactBank48

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row4390 : (packedStencil 3 4390).NamedBank := by
  have cert := CompactRows.cover3_4390
  have equal : beta1betaModes.m4390.bad = Sparsebeta1betaPlan279.bad4390 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan279.codes4390 Sparsebeta1betaPlan279.d4390
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan279.ok4390

theorem row2932 : (packedStencil 3 2932).NamedBank := by
  have cert := CompactRows.cover3_2932
  have equal : beta1betaModes.m2932.bad = Sparsebeta1betaPlan152.bad2932 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan152.codes2932 Sparsebeta1betaPlan152.d2932
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan152.ok2932

theorem row1474 : (packedStencil 3 1474).NamedBank := by
  have cert := CompactRows.cover3_1474
  have equal : beta1betaModes.m1474.bad = Sparsebeta1betaPlan93.bad1474 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan93.codes1474 Sparsebeta1betaPlan93.d1474
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan93.ok1474

theorem row2446 : (packedStencil 3 2446).NamedBank := by
  have cert := CompactRows.cover3_2446
  have equal : beta1betaModes.m2446.bad = Sparsebeta1betaPlan116.bad2446 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan116.codes2446 Sparsebeta1betaPlan116.d2446
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan116.ok2446

theorem row988 : (packedStencil 3 988).NamedBank := by
  have cert := CompactRows.cover3_988
  have equal : beta1betaModes.m988.bad = Sparsebeta1betaPlan54.bad988 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan54.codes988 Sparsebeta1betaPlan54.d988
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan54.ok988

theorem row502 : (packedStencil 3 502).NamedBank := by
  have cert := CompactRows.cover3_502
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

theorem row2284 : (packedStencil 3 2284).NamedBank := by
  have cert := CompactRows.cover3_2284
  have equal : beta1betaModes.m2284.bad = Sparsebeta1betaPlan112.bad2284 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan112.codes2284 Sparsebeta1betaPlan112.d2284
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan112.ok2284

theorem row826 : (packedStencil 3 826).NamedBank := by
  have cert := CompactRows.cover3_826
  have equal : beta1betaModes.m826.bad = Sparsebeta1betaPlan50.bad826 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan50.codes826 Sparsebeta1betaPlan50.d826
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan50.ok826

theorem row340 : (packedStencil 3 340).NamedBank := by
  have cert := CompactRows.cover3_340
  have equal : beta1betaModes.m340.bad = Sparsebeta1betaPlan7.bad340 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan7.codes340 Sparsebeta1betaPlan7.d340
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan7.ok340

theorem row178 : (packedStencil 3 178).NamedBank := by
  have cert := CompactRows.cover3_178
  exact SparsePlan.bank_fixed cert 13 (by decide +kernel) (by decide +kernel)

theorem row2230 : (packedStencil 3 2230).NamedBank := by
  have cert := CompactRows.cover3_2230
  have equal : beta1betaModes.m2230.bad = Sparsebeta1betaPlan111.bad2230 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan111.codes2230 Sparsebeta1betaPlan111.d2230
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan111.ok2230

theorem row772 : (packedStencil 3 772).NamedBank := by
  have cert := CompactRows.cover3_772
  have equal : beta1betaModes.m772.bad = Sparsebeta1betaPlan48.bad772 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan48.codes772 Sparsebeta1betaPlan48.d772
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan48.ok772

def codes : List ℕ := [4390,2932,1474,2446,988,502,2284,826,340,178,2230,772]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row4390
  · exact row2932
  · exact row1474
  · exact row2446
  · exact row988
  · exact row502
  · exact row2284
  · exact row826
  · exact row340
  · exact row178
  · exact row2230
  · exact row772

end Seven.GateCore.beta1betaCompactBank48
