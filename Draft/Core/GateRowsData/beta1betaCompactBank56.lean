module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan118
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan155
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan169
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan57
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan83
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read1
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank56

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1706 : (packedStencil 3 1706).NamedBank := by
  have cert := CompactRows.cover3_1706
  exact SparsePlan.bank_fixed cert 45 (by decide +kernel) (by decide +kernel)

theorem row2678 : (packedStencil 3 2678).NamedBank := by
  have cert := CompactRows.cover3_2678
  exact SparsePlan.bank_fixed cert 193 (by decide +kernel) (by decide +kernel)

theorem row1220 : (packedStencil 3 1220).NamedBank := by
  have cert := CompactRows.cover3_1220
  have equal : beta1betaModes.m1220.bad = Sparsebeta1betaPlan83.bad1220 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan83.codes1220 Sparsebeta1betaPlan83.d1220
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan83.ok1220

theorem row4460 : (packedStencil 3 4460).NamedBank := by
  have cert := CompactRows.cover3_4460
  exact SparsePlan.bank_fixed cert 227 (by decide +kernel) (by decide +kernel)

theorem row3002 : (packedStencil 3 3002).NamedBank := by
  have cert := CompactRows.cover3_3002
  have equal : beta1betaModes.m3002.bad = Sparsebeta1betaPlan169.bad3002 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan169.codes3002 Sparsebeta1betaPlan169.d3002
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan169.ok3002

theorem row1544 : (packedStencil 3 1544).NamedBank := by
  have cert := CompactRows.cover3_1544
  exact SparsePlan.bank_fixed cert 45 (by decide +kernel) (by decide +kernel)

theorem row2516 : (packedStencil 3 2516).NamedBank := by
  have cert := CompactRows.cover3_2516
  have equal : beta1betaModes.m2516.bad = Sparsebeta1betaPlan118.bad2516 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan118.codes2516 Sparsebeta1betaPlan118.d2516
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan118.ok2516

theorem row1058 : (packedStencil 3 1058).NamedBank := by
  have cert := CompactRows.cover3_1058
  have equal : beta1betaModes.m1058.bad = Sparsebeta1betaPlan57.bad1058 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan57.codes1058 Sparsebeta1betaPlan57.d1058
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan57.ok1058

theorem row2354 : (packedStencil 3 2354).NamedBank := by
  have cert := CompactRows.cover3_2354
  exact SparsePlan.bank_fixed cert 101 (by decide +kernel) (by decide +kernel)

theorem row896 : (packedStencil 3 896).NamedBank := by
  have cert := CompactRows.cover3_896
  exact SparsePlan.bank_fixed cert 11 (by decide +kernel) (by decide +kernel)

theorem row4406 : (packedStencil 3 4406).NamedBank := by
  have cert := CompactRows.cover3_4406
  exact SparsePlan.bank_fixed cert 227 (by decide +kernel) (by decide +kernel)

theorem row2948 : (packedStencil 3 2948).NamedBank := by
  have cert := CompactRows.cover3_2948
  have equal : beta1betaModes.m2948.bad = Sparsebeta1betaPlan155.bad2948 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan155.codes2948 Sparsebeta1betaPlan155.d2948
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan155.ok2948

def codes : List ℕ := [1706,2678,1220,4460,3002,1544,2516,1058,2354,896,4406,2948]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1706
  · exact row2678
  · exact row1220
  · exact row4460
  · exact row3002
  · exact row1544
  · exact row2516
  · exact row1058
  · exact row2354
  · exact row896
  · exact row4406
  · exact row2948

end Seven.GateCore.beta1betaCompactBank56
