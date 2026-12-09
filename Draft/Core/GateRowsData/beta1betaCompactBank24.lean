module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan113
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan117
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan154
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan17
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan2
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan36
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan51
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan55
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read1
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read1
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank24

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2472 : (packedStencil 3 2472).NamedBank := by
  have cert := CompactRows.cover3_2472
  have equal : beta1betaModes.m2472.bad = Sparsebeta1betaPlan117.bad2472 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan117.codes2472 Sparsebeta1betaPlan117.d2472
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan117.ok2472

theorem row1014 : (packedStencil 3 1014).NamedBank := by
  have cert := CompactRows.cover3_1014
  have equal : beta1betaModes.m1014.bad = Sparsebeta1betaPlan55.bad1014 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan55.codes1014 Sparsebeta1betaPlan55.d1014
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan55.ok1014

theorem row528 : (packedStencil 3 528).NamedBank := by
  have cert := CompactRows.cover3_528
  have equal : beta1betaModes.m528.bad = Sparsebeta1betaPlan36.bad528 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan36.codes528 Sparsebeta1betaPlan36.d528
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan36.ok528

theorem row2310 : (packedStencil 3 2310).NamedBank := by
  have cert := CompactRows.cover3_2310
  have equal : beta1betaModes.m2310.bad = Sparsebeta1betaPlan113.bad2310 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan113.codes2310 Sparsebeta1betaPlan113.d2310
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan113.ok2310

theorem row852 : (packedStencil 3 852).NamedBank := by
  have cert := CompactRows.cover3_852
  have equal : beta1betaModes.m852.bad = Sparsebeta1betaPlan51.bad852 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan51.codes852 Sparsebeta1betaPlan51.d852
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan51.ok852

theorem row366 : (packedStencil 3 366).NamedBank := by
  have cert := CompactRows.cover3_366
  have equal : beta1betaModes.m366.bad = Sparsebeta1betaPlan17.bad366 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan17.codes366 Sparsebeta1betaPlan17.d366
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan17.ok366

theorem row204 : (packedStencil 3 204).NamedBank := by
  have cert := CompactRows.cover3_204
  have equal : beta1betaModes.m204.bad = Sparsebeta1betaPlan2.bad204 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan2.codes204 Sparsebeta1betaPlan2.d204
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan2.ok204

theorem row2256 : (packedStencil 3 2256).NamedBank := by
  have cert := CompactRows.cover3_2256
  exact SparsePlan.bank_fixed cert 227 (by decide +kernel) (by decide +kernel)

theorem row798 : (packedStencil 3 798).NamedBank := by
  have cert := CompactRows.cover3_798
  exact SparsePlan.bank_fixed cert 47 (by decide +kernel) (by decide +kernel)

theorem row312 : (packedStencil 3 312).NamedBank := by
  have cert := CompactRows.cover3_312
  exact SparsePlan.bank_fixed cert 203 (by decide +kernel) (by decide +kernel)

theorem row150 : (packedStencil 3 150).NamedBank := by
  have cert := CompactRows.cover3_150
  exact SparsePlan.bank_fixed cert 71 (by decide +kernel) (by decide +kernel)

theorem row2940 : (packedStencil 3 2940).NamedBank := by
  have cert := CompactRows.cover3_2940
  have equal : beta1betaModes.m2940.bad = Sparsebeta1betaPlan154.bad2940 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan154.codes2940 Sparsebeta1betaPlan154.d2940
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan154.ok2940

def codes : List ℕ := [2472,1014,528,2310,852,366,204,2256,798,312,150,2940]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row2472
  · exact row1014
  · exact row528
  · exact row2310
  · exact row852
  · exact row366
  · exact row204
  · exact row2256
  · exact row798
  · exact row312
  · exact row150
  · exact row2940

end Seven.GateCore.beta1betaCompactBank24
