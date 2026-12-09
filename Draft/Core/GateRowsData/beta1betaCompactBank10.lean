module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan126
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan179
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan226
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan238
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan262
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan272
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan290
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan314
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan324
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan66
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read4
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank10

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row5376 : (packedStencil 3 5376).NamedBank := by
  have cert := CompactRows.cover3_5376
  have equal : beta1betaModes.m5376.bad = Sparsebeta1betaPlan324.bad5376 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan324.codes5376 Sparsebeta1betaPlan324.d5376
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan324.ok5376

theorem row3918 : (packedStencil 3 3918).NamedBank := by
  have cert := CompactRows.cover3_3918
  have equal : beta1betaModes.m3918.bad = Sparsebeta1betaPlan272.bad3918 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan272.codes3918 Sparsebeta1betaPlan272.d3918
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan272.ok3918

theorem row4890 : (packedStencil 3 4890).NamedBank := by
  have cert := CompactRows.cover3_4890
  exact SparsePlan.bank_fixed cert 161 (by decide +kernel) (by decide +kernel)

theorem row3432 : (packedStencil 3 3432).NamedBank := by
  have cert := CompactRows.cover3_3432
  have equal : beta1betaModes.m3432.bad = Sparsebeta1betaPlan238.bad3432 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan238.codes3432 Sparsebeta1betaPlan238.d3432
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan238.ok3432

theorem row1974 : (packedStencil 3 1974).NamedBank := by
  have cert := CompactRows.cover3_1974
  exact SparsePlan.bank_fixed cert 161 (by decide +kernel) (by decide +kernel)

theorem row3027 : (packedStencil 3 3027).NamedBank := by
  have cert := CompactRows.cover3_3027
  have equal : beta1betaModes.m3027.bad = Sparsebeta1betaPlan179.bad3027 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan179.codes3027 Sparsebeta1betaPlan179.d3027
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan179.ok3027

theorem row5214 : (packedStencil 3 5214).NamedBank := by
  have cert := CompactRows.cover3_5214
  have equal : beta1betaModes.m5214.bad = Sparsebeta1betaPlan314.bad5214 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan314.codes5214 Sparsebeta1betaPlan314.d5214
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan314.ok5214

theorem row3756 : (packedStencil 3 3756).NamedBank := by
  have cert := CompactRows.cover3_3756
  have equal : beta1betaModes.m3756.bad = Sparsebeta1betaPlan262.bad3756 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan262.codes3756 Sparsebeta1betaPlan262.d3756
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan262.ok3756

theorem row2541 : (packedStencil 3 2541).NamedBank := by
  have cert := CompactRows.cover3_2541
  have equal : beta1betaModes.m2541.bad = Sparsebeta1betaPlan126.bad2541 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan126.codes2541 Sparsebeta1betaPlan126.d2541
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan126.ok2541

theorem row4728 : (packedStencil 3 4728).NamedBank := by
  have cert := CompactRows.cover3_4728
  have equal : beta1betaModes.m4728.bad = Sparsebeta1betaPlan290.bad4728 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan290.codes4728 Sparsebeta1betaPlan290.d4728
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan290.ok4728

theorem row1083 : (packedStencil 3 1083).NamedBank := by
  have cert := CompactRows.cover3_1083
  have equal : beta1betaModes.m1083.bad = Sparsebeta1betaPlan66.bad1083 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan66.codes1083 Sparsebeta1betaPlan66.d1083
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan66.ok1083

theorem row3270 : (packedStencil 3 3270).NamedBank := by
  have cert := CompactRows.cover3_3270
  have equal : beta1betaModes.m3270.bad = Sparsebeta1betaPlan226.bad3270 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan226.codes3270 Sparsebeta1betaPlan226.d3270
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan226.ok3270

def codes : List ℕ := [5376,3918,4890,3432,1974,3027,5214,3756,2541,4728,1083,3270]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row5376
  · exact row3918
  · exact row4890
  · exact row3432
  · exact row1974
  · exact row3027
  · exact row5214
  · exact row3756
  · exact row2541
  · exact row4728
  · exact row1083
  · exact row3270

end Seven.GateCore.beta1betaCompactBank10
