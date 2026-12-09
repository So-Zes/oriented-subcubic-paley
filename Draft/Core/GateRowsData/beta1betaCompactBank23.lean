module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan122
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan161
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan174
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan27
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan39
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan61
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan95
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read1
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank23

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row4470 : (packedStencil 3 4470).NamedBank := by
  have cert := CompactRows.cover3_4470
  exact SparsePlan.bank_fixed cert 227 (by decide +kernel) (by decide +kernel)

theorem row3012 : (packedStencil 3 3012).NamedBank := by
  have cert := CompactRows.cover3_3012
  have equal : beta1betaModes.m3012.bad = Sparsebeta1betaPlan174.bad3012 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan174.codes3012 Sparsebeta1betaPlan174.d3012
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan174.ok3012

theorem row1554 : (packedStencil 3 1554).NamedBank := by
  have cert := CompactRows.cover3_1554
  have equal : beta1betaModes.m1554.bad = Sparsebeta1betaPlan95.bad1554 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan95.codes1554 Sparsebeta1betaPlan95.d1554
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan95.ok1554

theorem row2526 : (packedStencil 3 2526).NamedBank := by
  have cert := CompactRows.cover3_2526
  have equal : beta1betaModes.m2526.bad = Sparsebeta1betaPlan122.bad2526 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan122.codes2526 Sparsebeta1betaPlan122.d2526
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan122.ok2526

theorem row1068 : (packedStencil 3 1068).NamedBank := by
  have cert := CompactRows.cover3_1068
  have equal : beta1betaModes.m1068.bad = Sparsebeta1betaPlan61.bad1068 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan61.codes1068 Sparsebeta1betaPlan61.d1068
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan61.ok1068

theorem row582 : (packedStencil 3 582).NamedBank := by
  have cert := CompactRows.cover3_582
  have equal : beta1betaModes.m582.bad = Sparsebeta1betaPlan39.bad582 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan39.codes582 Sparsebeta1betaPlan39.d582
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan39.ok582

theorem row2364 : (packedStencil 3 2364).NamedBank := by
  have cert := CompactRows.cover3_2364
  exact SparsePlan.bank_fixed cert 11 (by decide +kernel) (by decide +kernel)

theorem row906 : (packedStencil 3 906).NamedBank := by
  have cert := CompactRows.cover3_906
  exact SparsePlan.bank_fixed cert 11 (by decide +kernel) (by decide +kernel)

theorem row420 : (packedStencil 3 420).NamedBank := by
  have cert := CompactRows.cover3_420
  have equal : beta1betaModes.m420.bad = Sparsebeta1betaPlan27.bad420 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan27.codes420 Sparsebeta1betaPlan27.d420
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan27.ok420

theorem row4416 : (packedStencil 3 4416).NamedBank := by
  have cert := CompactRows.cover3_4416
  exact SparsePlan.bank_fixed cert 227 (by decide +kernel) (by decide +kernel)

theorem row2958 : (packedStencil 3 2958).NamedBank := by
  have cert := CompactRows.cover3_2958
  have equal : beta1betaModes.m2958.bad = Sparsebeta1betaPlan161.bad2958 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan161.codes2958 Sparsebeta1betaPlan161.d2958
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan161.ok2958

theorem row1500 : (packedStencil 3 1500).NamedBank := by
  have cert := CompactRows.cover3_1500
  exact SparsePlan.bank_fixed cert 101 (by decide +kernel) (by decide +kernel)

def codes : List ℕ := [4470,3012,1554,2526,1068,582,2364,906,420,4416,2958,1500]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row4470
  · exact row3012
  · exact row1554
  · exact row2526
  · exact row1068
  · exact row582
  · exact row2364
  · exact row906
  · exact row420
  · exact row4416
  · exact row2958
  · exact row1500

end Seven.GateCore.beta1betaCompactBank23
