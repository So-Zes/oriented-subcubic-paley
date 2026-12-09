module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan118
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan123
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan162
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan55
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan62
public import Draft.Core.GateRowsData.beta1betaModesPart2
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

namespace Seven.GateCore.beta1betaCompactBank35

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2530 : (packedStencil 3 2530).NamedBank := by
  have cert := CompactRows.cover3_2530
  have equal : beta1betaModes.m2530.bad = Sparsebeta1betaPlan123.bad2530 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan123.codes2530 Sparsebeta1betaPlan123.d2530
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan123.ok2530

theorem row1072 : (packedStencil 3 1072).NamedBank := by
  have cert := CompactRows.cover3_1072
  have equal : beta1betaModes.m1072.bad = Sparsebeta1betaPlan62.bad1072 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan62.codes1072 Sparsebeta1betaPlan62.d1072
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan62.ok1072

theorem row586 : (packedStencil 3 586).NamedBank := by
  have cert := CompactRows.cover3_586
  exact SparsePlan.bank_fixed cert 135 (by decide +kernel) (by decide +kernel)

theorem row2368 : (packedStencil 3 2368).NamedBank := by
  have cert := CompactRows.cover3_2368
  exact SparsePlan.bank_fixed cert 11 (by decide +kernel) (by decide +kernel)

theorem row910 : (packedStencil 3 910).NamedBank := by
  have cert := CompactRows.cover3_910
  exact SparsePlan.bank_fixed cert 11 (by decide +kernel) (by decide +kernel)

theorem row424 : (packedStencil 3 424).NamedBank := by
  have cert := CompactRows.cover3_424
  exact SparsePlan.bank_fixed cert 135 (by decide +kernel) (by decide +kernel)

theorem row4420 : (packedStencil 3 4420).NamedBank := by
  have cert := CompactRows.cover3_4420
  exact SparsePlan.bank_fixed cert 227 (by decide +kernel) (by decide +kernel)

theorem row2962 : (packedStencil 3 2962).NamedBank := by
  have cert := CompactRows.cover3_2962
  have equal : beta1betaModes.m2962.bad = Sparsebeta1betaPlan162.bad2962 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan162.codes2962 Sparsebeta1betaPlan162.d2962
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan162.ok2962

theorem row1504 : (packedStencil 3 1504).NamedBank := by
  have cert := CompactRows.cover3_1504
  exact SparsePlan.bank_fixed cert 45 (by decide +kernel) (by decide +kernel)

theorem row2476 : (packedStencil 3 2476).NamedBank := by
  have cert := CompactRows.cover3_2476
  have equal : beta1betaModes.m2476.bad = Sparsebeta1betaPlan118.bad2476 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan118.codes2476 Sparsebeta1betaPlan118.d2476
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan118.ok2476

theorem row1018 : (packedStencil 3 1018).NamedBank := by
  have cert := CompactRows.cover3_1018
  have equal : beta1betaModes.m1018.bad = Sparsebeta1betaPlan55.bad1018 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan55.codes1018 Sparsebeta1betaPlan55.d1018
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan55.ok1018

theorem row532 : (packedStencil 3 532).NamedBank := by
  have cert := CompactRows.cover3_532
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

def codes : List ℕ := [2530,1072,586,2368,910,424,4420,2962,1504,2476,1018,532]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row2530
  · exact row1072
  · exact row586
  · exact row2368
  · exact row910
  · exact row424
  · exact row4420
  · exact row2962
  · exact row1504
  · exact row2476
  · exact row1018
  · exact row532

end Seven.GateCore.beta1betaCompactBank35
