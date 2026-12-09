module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.BetaScalarReading3
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan138
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan146
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan193
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan214
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan254
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan285
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan306
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan80
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan90
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan97
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan99
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read4
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank28

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2782 : (packedStencil 3 2782).NamedBank := by
  have cert := CompactRows.cover3_2782
  have equal : beta1betaModes.m2782.bad = Sparsebeta1betaPlan146.bad2782 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan146.codes2782 Sparsebeta1betaPlan146.d2782
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan146.ok2782

theorem row1324 : (packedStencil 3 1324).NamedBank := by
  have cert := CompactRows.cover3_1324
  have equal : beta1betaModes.m1324.bad = Sparsebeta1betaPlan90.bad1324 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan90.codes1324 Sparsebeta1betaPlan90.d1324
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan90.ok1324

theorem row4564 : (packedStencil 3 4564).NamedBank := by
  have cert := CompactRows.cover3_4564
  exact SparsePlan.bank_fixed cert 227 (by decide +kernel) (by decide +kernel)

theorem row3106 : (packedStencil 3 3106).NamedBank := by
  have cert := CompactRows.cover3_3106
  have equal : beta1betaModes.m3106.bad = Sparsebeta1betaPlan193.bad3106 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan193.codes3106 Sparsebeta1betaPlan193.d3106
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan193.ok3106

theorem row1648 : (packedStencil 3 1648).NamedBank := by
  have cert := CompactRows.cover3_1648
  have equal : beta1betaModes.m1648.bad = Sparsebeta1betaPlan97.bad1648 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan97.codes1648 Sparsebeta1betaPlan97.d1648
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan97.ok1648

theorem row2620 : (packedStencil 3 2620).NamedBank := by
  have cert := CompactRows.cover3_2620
  have equal : beta1betaModes.m2620.bad = Sparsebeta1betaPlan138.bad2620 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan138.codes2620 Sparsebeta1betaPlan138.d2620
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan138.ok2620

theorem row1162 : (packedStencil 3 1162).NamedBank := by
  have cert := CompactRows.cover3_1162
  have equal : beta1betaModes.m1162.bad = Sparsebeta1betaPlan80.bad1162 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan80.codes1162 Sparsebeta1betaPlan80.d1162
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan80.ok1162

theorem row5158 : (packedStencil 3 5158).NamedBank := by
  have cert := CompactRows.cover3_5158
  have equal : beta1betaModes.m5158.bad = Sparsebeta1betaPlan306.bad5158 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan306.codes5158 Sparsebeta1betaPlan306.d5158
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan306.ok5158

theorem row3700 : (packedStencil 3 3700).NamedBank := by
  have cert := CompactRows.cover3_3700
  have equal : beta1betaModes.m3700.bad = Sparsebeta1betaPlan254.bad3700 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan254.codes3700 Sparsebeta1betaPlan254.d3700
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan254.ok3700

theorem row4672 : (packedStencil 3 4672).NamedBank := by
  have cert := CompactRows.cover3_4672
  have equal : beta1betaModes.m4672.bad = Sparsebeta1betaPlan285.bad4672 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan285.codes4672 Sparsebeta1betaPlan285.d4672
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan285.ok4672

theorem row3214 : (packedStencil 3 3214).NamedBank := by
  have cert := CompactRows.cover3_3214
  have equal : beta1betaModes.m3214.bad = Sparsebeta1betaPlan214.bad3214 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan214.codes3214 Sparsebeta1betaPlan214.d3214
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan214.ok3214

theorem row1756 : (packedStencil 3 1756).NamedBank := by
  have cert := CompactRows.cover3_1756
  have equal : beta1betaModes.m1756.bad = Sparsebeta1betaPlan99.bad1756 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan99.codes1756 Sparsebeta1betaPlan99.d1756
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan99.ok1756

def codes : List ℕ := [2782,1324,4564,3106,1648,2620,1162,5158,3700,4672,3214,1756]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row2782
  · exact row1324
  · exact row4564
  · exact row3106
  · exact row1648
  · exact row2620
  · exact row1162
  · exact row5158
  · exact row3700
  · exact row4672
  · exact row3214
  · exact row1756

end Seven.GateCore.beta1betaCompactBank28
