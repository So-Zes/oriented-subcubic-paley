module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading3
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan206
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan229
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan241
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan263
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan274
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan292
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan295
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan315
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan323
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan326
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read4
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank26

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row5428 : (packedStencil 3 5428).NamedBank := by
  have cert := CompactRows.cover3_5428
  have equal : beta1betaModes.m5428.bad = Sparsebeta1betaPlan326.bad5428 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan326.codes5428 Sparsebeta1betaPlan326.d5428
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan326.ok5428

theorem row3970 : (packedStencil 3 3970).NamedBank := by
  have cert := CompactRows.cover3_3970
  have equal : beta1betaModes.m3970.bad = Sparsebeta1betaPlan274.bad3970 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan274.codes3970 Sparsebeta1betaPlan274.d3970
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan274.ok3970

theorem row4942 : (packedStencil 3 4942).NamedBank := by
  have cert := CompactRows.cover3_4942
  have equal : beta1betaModes.m4942.bad = Sparsebeta1betaPlan295.bad4942 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan295.codes4942 Sparsebeta1betaPlan295.d4942
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan295.ok4942

theorem row3484 : (packedStencil 3 3484).NamedBank := by
  have cert := CompactRows.cover3_3484
  have equal : beta1betaModes.m3484.bad = Sparsebeta1betaPlan241.bad3484 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan241.codes3484 Sparsebeta1betaPlan241.d3484
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan241.ok3484

theorem row2026 : (packedStencil 3 2026).NamedBank := by
  have cert := CompactRows.cover3_2026
  exact SparsePlan.bank_fixed cert 45 (by decide +kernel) (by decide +kernel)

theorem row5266 : (packedStencil 3 5266).NamedBank := by
  have cert := CompactRows.cover3_5266
  have equal : beta1betaModes.m5266.bad = Sparsebeta1betaPlan315.bad5266 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan315.codes5266 Sparsebeta1betaPlan315.d5266
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan315.ok5266

theorem row3808 : (packedStencil 3 3808).NamedBank := by
  have cert := CompactRows.cover3_3808
  have equal : beta1betaModes.m3808.bad = Sparsebeta1betaPlan263.bad3808 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan263.codes3808 Sparsebeta1betaPlan263.d3808
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan263.ok3808

theorem row4780 : (packedStencil 3 4780).NamedBank := by
  have cert := CompactRows.cover3_4780
  have equal : beta1betaModes.m4780.bad = Sparsebeta1betaPlan292.bad4780 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan292.codes4780 Sparsebeta1betaPlan292.d4780
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan292.ok4780

theorem row3322 : (packedStencil 3 3322).NamedBank := by
  have cert := CompactRows.cover3_3322
  have equal : beta1betaModes.m3322.bad = Sparsebeta1betaPlan229.bad3322 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan229.codes3322 Sparsebeta1betaPlan229.d3322
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan229.ok3322

theorem row1864 : (packedStencil 3 1864).NamedBank := by
  have cert := CompactRows.cover3_1864
  exact SparsePlan.bank_fixed cert 45 (by decide +kernel) (by decide +kernel)

theorem row3187 : (packedStencil 3 3187).NamedBank := by
  have cert := CompactRows.cover3_3187
  have equal : beta1betaModes.m3187.bad = Sparsebeta1betaPlan206.bad3187 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan206.codes3187 Sparsebeta1betaPlan206.d3187
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan206.ok3187

theorem row5374 : (packedStencil 3 5374).NamedBank := by
  have cert := CompactRows.cover3_5374
  have equal : beta1betaModes.m5374.bad = Sparsebeta1betaPlan323.bad5374 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan323.codes5374 Sparsebeta1betaPlan323.d5374
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan323.ok5374

def codes : List ℕ := [5428,3970,4942,3484,2026,5266,3808,4780,3322,1864,3187,5374]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row5428
  · exact row3970
  · exact row4942
  · exact row3484
  · exact row2026
  · exact row5266
  · exact row3808
  · exact row4780
  · exact row3322
  · exact row1864
  · exact row3187
  · exact row5374

end Seven.GateCore.beta1betaCompactBank26
