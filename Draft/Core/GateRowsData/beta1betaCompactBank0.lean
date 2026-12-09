module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading3
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan111
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan224
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan232
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan244
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan264
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan277
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan294
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan296
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan316
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan329
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read4
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank0

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row5616 : (packedStencil 3 5616).NamedBank := by
  have cert := CompactRows.cover3_5616
  exact SparsePlan.bank_fixed cert 129 (by decide +kernel) (by decide +kernel)

theorem row4158 : (packedStencil 3 4158).NamedBank := by
  have cert := CompactRows.cover3_4158
  exact SparsePlan.bank_fixed cert 129 (by decide +kernel) (by decide +kernel)

theorem row3267 : (packedStencil 3 3267).NamedBank := by
  have cert := CompactRows.cover3_3267
  have equal : beta1betaModes.m3267.bad = Sparsebeta1betaPlan224.bad3267 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan224.codes3267 Sparsebeta1betaPlan224.d3267
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan224.ok3267

theorem row5454 : (packedStencil 3 5454).NamedBank := by
  have cert := CompactRows.cover3_5454
  have equal : beta1betaModes.m5454.bad = Sparsebeta1betaPlan329.bad5454 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan329.codes5454 Sparsebeta1betaPlan329.d5454
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan329.ok5454

theorem row3996 : (packedStencil 3 3996).NamedBank := by
  have cert := CompactRows.cover3_3996
  have equal : beta1betaModes.m3996.bad = Sparsebeta1betaPlan277.bad3996 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan277.codes3996 Sparsebeta1betaPlan277.d3996
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan277.ok3996

theorem row4968 : (packedStencil 3 4968).NamedBank := by
  have cert := CompactRows.cover3_4968
  have equal : beta1betaModes.m4968.bad = Sparsebeta1betaPlan296.bad4968 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan296.codes4968 Sparsebeta1betaPlan296.d4968
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan296.ok4968

theorem row3510 : (packedStencil 3 3510).NamedBank := by
  have cert := CompactRows.cover3_3510
  have equal : beta1betaModes.m3510.bad = Sparsebeta1betaPlan244.bad3510 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan244.codes3510 Sparsebeta1betaPlan244.d3510
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan244.ok3510

theorem row2052 : (packedStencil 3 2052).NamedBank := by
  have cert := CompactRows.cover3_2052
  have equal : beta1betaModes.m2052.bad = Sparsebeta1betaPlan111.bad2052 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan111.codes2052 Sparsebeta1betaPlan111.d2052
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan111.ok2052

theorem row5292 : (packedStencil 3 5292).NamedBank := by
  have cert := CompactRows.cover3_5292
  have equal : beta1betaModes.m5292.bad = Sparsebeta1betaPlan316.bad5292 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan316.codes5292 Sparsebeta1betaPlan316.d5292
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan316.ok5292

theorem row3834 : (packedStencil 3 3834).NamedBank := by
  have cert := CompactRows.cover3_3834
  have equal : beta1betaModes.m3834.bad = Sparsebeta1betaPlan264.bad3834 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan264.codes3834 Sparsebeta1betaPlan264.d3834
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan264.ok3834

theorem row4806 : (packedStencil 3 4806).NamedBank := by
  have cert := CompactRows.cover3_4806
  have equal : beta1betaModes.m4806.bad = Sparsebeta1betaPlan294.bad4806 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan294.codes4806 Sparsebeta1betaPlan294.d4806
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan294.ok4806

theorem row3348 : (packedStencil 3 3348).NamedBank := by
  have cert := CompactRows.cover3_3348
  have equal : beta1betaModes.m3348.bad = Sparsebeta1betaPlan232.bad3348 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan232.codes3348 Sparsebeta1betaPlan232.d3348
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan232.ok3348

def codes : List ℕ := [5616,4158,3267,5454,3996,4968,3510,2052,5292,3834,4806,3348]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row5616
  · exact row4158
  · exact row3267
  · exact row5454
  · exact row3996
  · exact row4968
  · exact row3510
  · exact row2052
  · exact row5292
  · exact row3834
  · exact row4806
  · exact row3348

end Seven.GateCore.beta1betaCompactBank0
