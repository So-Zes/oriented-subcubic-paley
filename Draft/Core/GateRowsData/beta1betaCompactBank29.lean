module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan132
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan185
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan199
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan34
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan46
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan73
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan96
public import Draft.Core.GateRowsData.beta1betaModesPart2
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

namespace Seven.GateCore.beta1betaCompactBank29

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2728 : (packedStencil 3 2728).NamedBank := by
  have cert := CompactRows.cover3_2728
  exact SparsePlan.bank_fixed cert 193 (by decide +kernel) (by decide +kernel)

theorem row1270 : (packedStencil 3 1270).NamedBank := by
  have cert := CompactRows.cover3_1270
  exact SparsePlan.bank_fixed cert 193 (by decide +kernel) (by decide +kernel)

theorem row4510 : (packedStencil 3 4510).NamedBank := by
  have cert := CompactRows.cover3_4510
  exact SparsePlan.bank_fixed cert 161 (by decide +kernel) (by decide +kernel)

theorem row3052 : (packedStencil 3 3052).NamedBank := by
  have cert := CompactRows.cover3_3052
  have equal : beta1betaModes.m3052.bad = Sparsebeta1betaPlan185.bad3052 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan185.codes3052 Sparsebeta1betaPlan185.d3052
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan185.ok3052

theorem row1594 : (packedStencil 3 1594).NamedBank := by
  have cert := CompactRows.cover3_1594
  have equal : beta1betaModes.m1594.bad = Sparsebeta1betaPlan96.bad1594 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan96.codes1594 Sparsebeta1betaPlan96.d1594
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan96.ok1594

theorem row2566 : (packedStencil 3 2566).NamedBank := by
  have cert := CompactRows.cover3_2566
  have equal : beta1betaModes.m2566.bad = Sparsebeta1betaPlan132.bad2566 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan132.codes2566 Sparsebeta1betaPlan132.d2566
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan132.ok2566

theorem row1108 : (packedStencil 3 1108).NamedBank := by
  have cert := CompactRows.cover3_1108
  have equal : beta1betaModes.m1108.bad = Sparsebeta1betaPlan73.bad1108 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan73.codes1108 Sparsebeta1betaPlan73.d1108
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan73.ok1108

theorem row622 : (packedStencil 3 622).NamedBank := by
  have cert := CompactRows.cover3_622
  have equal : beta1betaModes.m622.bad = Sparsebeta1betaPlan46.bad622 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan46.codes622 Sparsebeta1betaPlan46.d622
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan46.ok622

theorem row2404 : (packedStencil 3 2404).NamedBank := by
  have cert := CompactRows.cover3_2404
  exact SparsePlan.bank_fixed cert 11 (by decide +kernel) (by decide +kernel)

theorem row946 : (packedStencil 3 946).NamedBank := by
  have cert := CompactRows.cover3_946
  exact SparsePlan.bank_fixed cert 135 (by decide +kernel) (by decide +kernel)

theorem row460 : (packedStencil 3 460).NamedBank := by
  have cert := CompactRows.cover3_460
  have equal : beta1betaModes.m460.bad = Sparsebeta1betaPlan34.bad460 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan34.codes460 Sparsebeta1betaPlan34.d460
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan34.ok460

theorem row3169 : (packedStencil 3 3169).NamedBank := by
  have cert := CompactRows.cover3_3169
  have equal : beta1betaModes.m3169.bad = Sparsebeta1betaPlan199.bad3169 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan199.codes3169 Sparsebeta1betaPlan199.d3169
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan199.ok3169

def codes : List ℕ := [2728,1270,4510,3052,1594,2566,1108,622,2404,946,460,3169]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row2728
  · exact row1270
  · exact row4510
  · exact row3052
  · exact row1594
  · exact row2566
  · exact row1108
  · exact row622
  · exact row2404
  · exact row946
  · exact row460
  · exact row3169

end Seven.GateCore.beta1betaCompactBank29
