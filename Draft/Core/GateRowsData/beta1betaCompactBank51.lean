module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan125
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan141
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan178
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan207
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan41
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan52
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan65
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan84
public import Draft.Core.GateRowsData.beta1betaModesPart4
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

namespace Seven.GateCore.beta1betaCompactBank51

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row3188 : (packedStencil 3 3188).NamedBank := by
  have cert := CompactRows.cover3_3188
  have equal : beta1betaModes.m3188.bad = Sparsebeta1betaPlan207.bad3188 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan207.codes3188 Sparsebeta1betaPlan207.d3188
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan207.ok3188

theorem row1730 : (packedStencil 3 1730).NamedBank := by
  have cert := CompactRows.cover3_1730
  exact SparsePlan.bank_fixed cert 101 (by decide +kernel) (by decide +kernel)

theorem row2702 : (packedStencil 3 2702).NamedBank := by
  have cert := CompactRows.cover3_2702
  have equal : beta1betaModes.m2702.bad = Sparsebeta1betaPlan141.bad2702 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan141.codes2702 Sparsebeta1betaPlan141.d2702
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan141.ok2702

theorem row1244 : (packedStencil 3 1244).NamedBank := by
  have cert := CompactRows.cover3_1244
  have equal : beta1betaModes.m1244.bad = Sparsebeta1betaPlan84.bad1244 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan84.codes1244 Sparsebeta1betaPlan84.d1244
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan84.ok1244

theorem row4484 : (packedStencil 3 4484).NamedBank := by
  have cert := CompactRows.cover3_4484
  exact SparsePlan.bank_fixed cert 227 (by decide +kernel) (by decide +kernel)

theorem row3026 : (packedStencil 3 3026).NamedBank := by
  have cert := CompactRows.cover3_3026
  have equal : beta1betaModes.m3026.bad = Sparsebeta1betaPlan178.bad3026 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan178.codes3026 Sparsebeta1betaPlan178.d3026
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan178.ok3026

theorem row1568 : (packedStencil 3 1568).NamedBank := by
  have cert := CompactRows.cover3_1568
  exact SparsePlan.bank_fixed cert 45 (by decide +kernel) (by decide +kernel)

theorem row2540 : (packedStencil 3 2540).NamedBank := by
  have cert := CompactRows.cover3_2540
  have equal : beta1betaModes.m2540.bad = Sparsebeta1betaPlan125.bad2540 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan125.codes2540 Sparsebeta1betaPlan125.d2540
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan125.ok2540

theorem row1082 : (packedStencil 3 1082).NamedBank := by
  have cert := CompactRows.cover3_1082
  have equal : beta1betaModes.m1082.bad = Sparsebeta1betaPlan65.bad1082 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan65.codes1082 Sparsebeta1betaPlan65.d1082
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan65.ok1082

theorem row596 : (packedStencil 3 596).NamedBank := by
  have cert := CompactRows.cover3_596
  have equal : beta1betaModes.m596.bad = Sparsebeta1betaPlan41.bad596 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan41.codes596 Sparsebeta1betaPlan41.d596
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan41.ok596

theorem row2378 : (packedStencil 3 2378).NamedBank := by
  have cert := CompactRows.cover3_2378
  exact SparsePlan.bank_fixed cert 101 (by decide +kernel) (by decide +kernel)

theorem row920 : (packedStencil 3 920).NamedBank := by
  have cert := CompactRows.cover3_920
  have equal : beta1betaModes.m920.bad = Sparsebeta1betaPlan52.bad920 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan52.codes920 Sparsebeta1betaPlan52.d920
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan52.ok920

def codes : List ℕ := [3188,1730,2702,1244,4484,3026,1568,2540,1082,596,2378,920]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row3188
  · exact row1730
  · exact row2702
  · exact row1244
  · exact row4484
  · exact row3026
  · exact row1568
  · exact row2540
  · exact row1082
  · exact row596
  · exact row2378
  · exact row920

end Seven.GateCore.beta1betaCompactBank51
