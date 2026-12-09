module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.BetaScalarReading3
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan100
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan118
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan143
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan168
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan219
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan233
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan256
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan285
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan308
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan56
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan86
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read4
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank37

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row3406 : (packedStencil 3 3406).NamedBank := by
  have cert := CompactRows.cover3_3406
  have equal : beta1betaModes.m3406.bad = Sparsebeta1betaPlan233.bad3406 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan233.codes3406 Sparsebeta1betaPlan233.d3406
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan233.ok3406

theorem row1948 : (packedStencil 3 1948).NamedBank := by
  have cert := CompactRows.cover3_1948
  exact SparsePlan.bank_fixed cert 45 (by decide +kernel) (by decide +kernel)

theorem row3001 : (packedStencil 3 3001).NamedBank := by
  have cert := CompactRows.cover3_3001
  have equal : beta1betaModes.m3001.bad = Sparsebeta1betaPlan168.bad3001 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan168.codes3001 Sparsebeta1betaPlan168.d3001
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan168.ok3001

theorem row5188 : (packedStencil 3 5188).NamedBank := by
  have cert := CompactRows.cover3_5188
  have equal : beta1betaModes.m5188.bad = Sparsebeta1betaPlan308.bad5188 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan308.codes5188 Sparsebeta1betaPlan308.d5188
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan308.ok5188

theorem row3730 : (packedStencil 3 3730).NamedBank := by
  have cert := CompactRows.cover3_3730
  have equal : beta1betaModes.m3730.bad = Sparsebeta1betaPlan256.bad3730 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan256.codes3730 Sparsebeta1betaPlan256.d3730
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan256.ok3730

theorem row2515 : (packedStencil 3 2515).NamedBank := by
  have cert := CompactRows.cover3_2515
  have equal : beta1betaModes.m2515.bad = Sparsebeta1betaPlan118.bad2515 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan118.codes2515 Sparsebeta1betaPlan118.d2515
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan118.ok2515

theorem row4702 : (packedStencil 3 4702).NamedBank := by
  have cert := CompactRows.cover3_4702
  have equal : beta1betaModes.m4702.bad = Sparsebeta1betaPlan285.bad4702 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan285.codes4702 Sparsebeta1betaPlan285.d4702
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan285.ok4702

theorem row1057 : (packedStencil 3 1057).NamedBank := by
  have cert := CompactRows.cover3_1057
  have equal : beta1betaModes.m1057.bad = Sparsebeta1betaPlan56.bad1057 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan56.codes1057 Sparsebeta1betaPlan56.d1057
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan56.ok1057

theorem row3244 : (packedStencil 3 3244).NamedBank := by
  have cert := CompactRows.cover3_3244
  have equal : beta1betaModes.m3244.bad = Sparsebeta1betaPlan219.bad3244 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan219.codes3244 Sparsebeta1betaPlan219.d3244
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan219.ok3244

theorem row1786 : (packedStencil 3 1786).NamedBank := by
  have cert := CompactRows.cover3_1786
  have equal : beta1betaModes.m1786.bad = Sparsebeta1betaPlan100.bad1786 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan100.codes1786 Sparsebeta1betaPlan100.d1786
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan100.ok1786

theorem row2758 : (packedStencil 3 2758).NamedBank := by
  have cert := CompactRows.cover3_2758
  have equal : beta1betaModes.m2758.bad = Sparsebeta1betaPlan143.bad2758 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan143.codes2758 Sparsebeta1betaPlan143.d2758
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan143.ok2758

theorem row1300 : (packedStencil 3 1300).NamedBank := by
  have cert := CompactRows.cover3_1300
  have equal : beta1betaModes.m1300.bad = Sparsebeta1betaPlan86.bad1300 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan86.codes1300 Sparsebeta1betaPlan86.d1300
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan86.ok1300

def codes : List ℕ := [3406,1948,3001,5188,3730,2515,4702,1057,3244,1786,2758,1300]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row3406
  · exact row1948
  · exact row3001
  · exact row5188
  · exact row3730
  · exact row2515
  · exact row4702
  · exact row1057
  · exact row3244
  · exact row1786
  · exact row2758
  · exact row1300

end Seven.GateCore.beta1betaCompactBank37
