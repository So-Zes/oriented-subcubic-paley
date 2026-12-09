module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.BetaScalarReading3
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan100
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan189
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan210
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan220
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan285
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan76
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan86
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read4
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank20

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row5190 : (packedStencil 3 5190).NamedBank := by
  have cert := CompactRows.cover3_5190
  exact SparsePlan.bank_fixed cert 71 (by decide +kernel) (by decide +kernel)

theorem row3732 : (packedStencil 3 3732).NamedBank := by
  have cert := CompactRows.cover3_3732
  exact SparsePlan.bank_fixed cert 71 (by decide +kernel) (by decide +kernel)

theorem row4704 : (packedStencil 3 4704).NamedBank := by
  have cert := CompactRows.cover3_4704
  have equal : beta1betaModes.m4704.bad = Sparsebeta1betaPlan285.bad4704 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan285.codes4704 Sparsebeta1betaPlan285.d4704
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan285.ok4704

theorem row3246 : (packedStencil 3 3246).NamedBank := by
  have cert := CompactRows.cover3_3246
  have equal : beta1betaModes.m3246.bad = Sparsebeta1betaPlan220.bad3246 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan220.codes3246 Sparsebeta1betaPlan220.d3246
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan220.ok3246

theorem row1788 : (packedStencil 3 1788).NamedBank := by
  have cert := CompactRows.cover3_1788
  have equal : beta1betaModes.m1788.bad = Sparsebeta1betaPlan100.bad1788 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan100.codes1788 Sparsebeta1betaPlan100.d1788
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan100.ok1788

theorem row2760 : (packedStencil 3 2760).NamedBank := by
  have cert := CompactRows.cover3_2760
  exact SparsePlan.bank_fixed cert 71 (by decide +kernel) (by decide +kernel)

theorem row1302 : (packedStencil 3 1302).NamedBank := by
  have cert := CompactRows.cover3_1302
  have equal : beta1betaModes.m1302.bad = Sparsebeta1betaPlan86.bad1302 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan86.codes1302 Sparsebeta1betaPlan86.d1302
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan86.ok1302

theorem row3084 : (packedStencil 3 3084).NamedBank := by
  have cert := CompactRows.cover3_3084
  have equal : beta1betaModes.m3084.bad = Sparsebeta1betaPlan189.bad3084 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan189.codes3084 Sparsebeta1betaPlan189.d3084
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan189.ok3084

theorem row2598 : (packedStencil 3 2598).NamedBank := by
  have cert := CompactRows.cover3_2598
  exact SparsePlan.bank_fixed cert 71 (by decide +kernel) (by decide +kernel)

theorem row1140 : (packedStencil 3 1140).NamedBank := by
  have cert := CompactRows.cover3_1140
  have equal : beta1betaModes.m1140.bad = Sparsebeta1betaPlan76.bad1140 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan76.codes1140 Sparsebeta1betaPlan76.d1140
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan76.ok1140

theorem row4650 : (packedStencil 3 4650).NamedBank := by
  have cert := CompactRows.cover3_4650
  exact SparsePlan.bank_fixed cert 237 (by decide +kernel) (by decide +kernel)

theorem row3192 : (packedStencil 3 3192).NamedBank := by
  have cert := CompactRows.cover3_3192
  have equal : beta1betaModes.m3192.bad = Sparsebeta1betaPlan210.bad3192 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan210.codes3192 Sparsebeta1betaPlan210.d3192
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan210.ok3192

def codes : List ℕ := [5190,3732,4704,3246,1788,2760,1302,3084,2598,1140,4650,3192]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row5190
  · exact row3732
  · exact row4704
  · exact row3246
  · exact row1788
  · exact row2760
  · exact row1302
  · exact row3084
  · exact row2598
  · exact row1140
  · exact row4650
  · exact row3192

end Seven.GateCore.beta1betaCompactBank20
