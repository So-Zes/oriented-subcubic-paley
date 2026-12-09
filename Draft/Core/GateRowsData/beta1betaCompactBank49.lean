module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan1
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan233
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan265
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan307
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan317
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan4
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read4
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read0
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank49

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row286 : (packedStencil 3 286).NamedBank := by
  have cert := CompactRows.cover3_286
  have equal : beta1betaModes.m286.bad = Sparsebeta1betaPlan4.bad286 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan4.codes286 Sparsebeta1betaPlan4.d286
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan4.ok286

theorem row124 : (packedStencil 3 124).NamedBank := by
  have cert := CompactRows.cover3_124
  have equal : beta1betaModes.m124.bad = Sparsebeta1betaPlan1.bad124 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan1.codes124 Sparsebeta1betaPlan1.d124
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan1.ok124

theorem row70 : (packedStencil 3 70).NamedBank := by
  have cert := CompactRows.cover3_70
  exact SparsePlan.bank_fixed cert 105 (by decide +kernel) (by decide +kernel)

theorem row2212 : (packedStencil 3 2212).NamedBank := by
  have cert := CompactRows.cover3_2212
  exact SparsePlan.bank_fixed cert 227 (by decide +kernel) (by decide +kernel)

theorem row754 : (packedStencil 3 754).NamedBank := by
  have cert := CompactRows.cover3_754
  exact SparsePlan.bank_fixed cert 135 (by decide +kernel) (by decide +kernel)

theorem row268 : (packedStencil 3 268).NamedBank := by
  have cert := CompactRows.cover3_268
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

theorem row106 : (packedStencil 3 106).NamedBank := by
  have cert := CompactRows.cover3_106
  exact Stencil.NamedBank.empty cert

theorem row52 : (packedStencil 3 52).NamedBank := by
  have cert := CompactRows.cover3_52
  exact Stencil.NamedBank.empty cert

theorem row5348 : (packedStencil 3 5348).NamedBank := by
  have cert := CompactRows.cover3_5348
  have equal : beta1betaModes.m5348.bad = Sparsebeta1betaPlan317.bad5348 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan317.codes5348 Sparsebeta1betaPlan317.d5348
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan317.ok5348

theorem row3890 : (packedStencil 3 3890).NamedBank := by
  have cert := CompactRows.cover3_3890
  have equal : beta1betaModes.m3890.bad = Sparsebeta1betaPlan265.bad3890 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan265.codes3890 Sparsebeta1betaPlan265.d3890
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan265.ok3890

theorem row3404 : (packedStencil 3 3404).NamedBank := by
  have cert := CompactRows.cover3_3404
  have equal : beta1betaModes.m3404.bad = Sparsebeta1betaPlan233.bad3404 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan233.codes3404 Sparsebeta1betaPlan233.d3404
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan233.ok3404

theorem row5186 : (packedStencil 3 5186).NamedBank := by
  have cert := CompactRows.cover3_5186
  have equal : beta1betaModes.m5186.bad = Sparsebeta1betaPlan307.bad5186 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan307.codes5186 Sparsebeta1betaPlan307.d5186
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan307.ok5186

def codes : List ℕ := [286,124,70,2212,754,268,106,52,5348,3890,3404,5186]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row286
  · exact row124
  · exact row70
  · exact row2212
  · exact row754
  · exact row268
  · exact row106
  · exact row52
  · exact row5348
  · exact row3890
  · exact row3404
  · exact row5186

end Seven.GateCore.beta1betaCompactBank49
