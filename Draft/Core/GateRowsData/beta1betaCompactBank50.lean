module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.BetaScalarReading3
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan135
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan142
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan188
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan217
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan250
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan255
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan285
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan302
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan76
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan85
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan99
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read4
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank50

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row3728 : (packedStencil 3 3728).NamedBank := by
  have cert := CompactRows.cover3_3728
  have equal : beta1betaModes.m3728.bad = Sparsebeta1betaPlan255.bad3728 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan255.codes3728 Sparsebeta1betaPlan255.d3728
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan255.ok3728

theorem row4700 : (packedStencil 3 4700).NamedBank := by
  have cert := CompactRows.cover3_4700
  have equal : beta1betaModes.m4700.bad = Sparsebeta1betaPlan285.bad4700 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan285.codes4700 Sparsebeta1betaPlan285.d4700
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan285.ok4700

theorem row3242 : (packedStencil 3 3242).NamedBank := by
  have cert := CompactRows.cover3_3242
  have equal : beta1betaModes.m3242.bad = Sparsebeta1betaPlan217.bad3242 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan217.codes3242 Sparsebeta1betaPlan217.d3242
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan217.ok3242

theorem row1784 : (packedStencil 3 1784).NamedBank := by
  have cert := CompactRows.cover3_1784
  have equal : beta1betaModes.m1784.bad = Sparsebeta1betaPlan99.bad1784 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan99.codes1784 Sparsebeta1betaPlan99.d1784
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan99.ok1784

theorem row2756 : (packedStencil 3 2756).NamedBank := by
  have cert := CompactRows.cover3_2756
  have equal : beta1betaModes.m2756.bad = Sparsebeta1betaPlan142.bad2756 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan142.codes2756 Sparsebeta1betaPlan142.d2756
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan142.ok2756

theorem row1298 : (packedStencil 3 1298).NamedBank := by
  have cert := CompactRows.cover3_1298
  have equal : beta1betaModes.m1298.bad = Sparsebeta1betaPlan85.bad1298 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan85.codes1298 Sparsebeta1betaPlan85.d1298
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan85.ok1298

theorem row3080 : (packedStencil 3 3080).NamedBank := by
  have cert := CompactRows.cover3_3080
  have equal : beta1betaModes.m3080.bad = Sparsebeta1betaPlan188.bad3080 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan188.codes3080 Sparsebeta1betaPlan188.d3080
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan188.ok3080

theorem row2594 : (packedStencil 3 2594).NamedBank := by
  have cert := CompactRows.cover3_2594
  have equal : beta1betaModes.m2594.bad = Sparsebeta1betaPlan135.bad2594 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan135.codes2594 Sparsebeta1betaPlan135.d2594
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan135.ok2594

theorem row1136 : (packedStencil 3 1136).NamedBank := by
  have cert := CompactRows.cover3_1136
  have equal : beta1betaModes.m1136.bad = Sparsebeta1betaPlan76.bad1136 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan76.codes1136 Sparsebeta1betaPlan76.d1136
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan76.ok1136

theorem row5132 : (packedStencil 3 5132).NamedBank := by
  have cert := CompactRows.cover3_5132
  have equal : beta1betaModes.m5132.bad = Sparsebeta1betaPlan302.bad5132 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan302.codes5132 Sparsebeta1betaPlan302.d5132
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan302.ok5132

theorem row3674 : (packedStencil 3 3674).NamedBank := by
  have cert := CompactRows.cover3_3674
  have equal : beta1betaModes.m3674.bad = Sparsebeta1betaPlan250.bad3674 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan250.codes3674 Sparsebeta1betaPlan250.d3674
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan250.ok3674

theorem row4646 : (packedStencil 3 4646).NamedBank := by
  have cert := CompactRows.cover3_4646
  exact SparsePlan.bank_fixed cert 161 (by decide +kernel) (by decide +kernel)

def codes : List ℕ := [3728,4700,3242,1784,2756,1298,3080,2594,1136,5132,3674,4646]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row3728
  · exact row4700
  · exact row3242
  · exact row1784
  · exact row2756
  · exact row1298
  · exact row3080
  · exact row2594
  · exact row1136
  · exact row5132
  · exact row3674
  · exact row4646

end Seven.GateCore.beta1betaCompactBank50
