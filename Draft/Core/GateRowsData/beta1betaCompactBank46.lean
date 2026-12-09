module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan119
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan156
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan170
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan280
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan58
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read1
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank46

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1708 : (packedStencil 3 1708).NamedBank := by
  have cert := CompactRows.cover3_1708
  exact SparsePlan.bank_fixed cert 237 (by decide +kernel) (by decide +kernel)

theorem row2680 : (packedStencil 3 2680).NamedBank := by
  have cert := CompactRows.cover3_2680
  exact SparsePlan.bank_fixed cert 193 (by decide +kernel) (by decide +kernel)

theorem row1222 : (packedStencil 3 1222).NamedBank := by
  have cert := CompactRows.cover3_1222
  exact SparsePlan.bank_fixed cert 193 (by decide +kernel) (by decide +kernel)

theorem row4462 : (packedStencil 3 4462).NamedBank := by
  have cert := CompactRows.cover3_4462
  exact SparsePlan.bank_fixed cert 161 (by decide +kernel) (by decide +kernel)

theorem row3004 : (packedStencil 3 3004).NamedBank := by
  have cert := CompactRows.cover3_3004
  have equal : beta1betaModes.m3004.bad = Sparsebeta1betaPlan170.bad3004 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan170.codes3004 Sparsebeta1betaPlan170.d3004
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan170.ok3004

theorem row1546 : (packedStencil 3 1546).NamedBank := by
  have cert := CompactRows.cover3_1546
  exact SparsePlan.bank_fixed cert 135 (by decide +kernel) (by decide +kernel)

theorem row2518 : (packedStencil 3 2518).NamedBank := by
  have cert := CompactRows.cover3_2518
  have equal : beta1betaModes.m2518.bad = Sparsebeta1betaPlan119.bad2518 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan119.codes2518 Sparsebeta1betaPlan119.d2518
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan119.ok2518

theorem row1060 : (packedStencil 3 1060).NamedBank := by
  have cert := CompactRows.cover3_1060
  have equal : beta1betaModes.m1060.bad = Sparsebeta1betaPlan58.bad1060 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan58.codes1060 Sparsebeta1betaPlan58.d1060
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan58.ok1060

theorem row2356 : (packedStencil 3 2356).NamedBank := by
  have cert := CompactRows.cover3_2356
  exact SparsePlan.bank_fixed cert 135 (by decide +kernel) (by decide +kernel)

theorem row898 : (packedStencil 3 898).NamedBank := by
  have cert := CompactRows.cover3_898
  exact SparsePlan.bank_fixed cert 203 (by decide +kernel) (by decide +kernel)

theorem row4408 : (packedStencil 3 4408).NamedBank := by
  have cert := CompactRows.cover3_4408
  have equal : beta1betaModes.m4408.bad = Sparsebeta1betaPlan280.bad4408 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan280.codes4408 Sparsebeta1betaPlan280.d4408
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan280.ok4408

theorem row2950 : (packedStencil 3 2950).NamedBank := by
  have cert := CompactRows.cover3_2950
  have equal : beta1betaModes.m2950.bad = Sparsebeta1betaPlan156.bad2950 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan156.codes2950 Sparsebeta1betaPlan156.d2950
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan156.ok2950

def codes : List ℕ := [1708,2680,1222,4462,3004,1546,2518,1060,2356,898,4408,2950]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1708
  · exact row2680
  · exact row1222
  · exact row4462
  · exact row3004
  · exact row1546
  · exact row2518
  · exact row1060
  · exact row2356
  · exact row898
  · exact row4408
  · exact row2950

end Seven.GateCore.beta1betaCompactBank46
