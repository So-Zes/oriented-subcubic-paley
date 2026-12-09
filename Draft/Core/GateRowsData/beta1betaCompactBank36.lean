module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan18
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan196
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan266
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan318
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan51
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read1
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

namespace Seven.GateCore.beta1betaCompactBank36

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2314 : (packedStencil 3 2314).NamedBank := by
  have cert := CompactRows.cover3_2314
  exact SparsePlan.bank_fixed cert 135 (by decide +kernel) (by decide +kernel)

theorem row856 : (packedStencil 3 856).NamedBank := by
  have cert := CompactRows.cover3_856
  have equal : beta1betaModes.m856.bad = Sparsebeta1betaPlan51.bad856 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan51.codes856 Sparsebeta1betaPlan51.d856
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan51.ok856

theorem row370 : (packedStencil 3 370).NamedBank := by
  have cert := CompactRows.cover3_370
  have equal : beta1betaModes.m370.bad = Sparsebeta1betaPlan18.bad370 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan18.codes370 Sparsebeta1betaPlan18.d370
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan18.ok370

theorem row208 : (packedStencil 3 208).NamedBank := by
  have cert := CompactRows.cover3_208
  exact SparsePlan.bank_fixed cert 135 (by decide +kernel) (by decide +kernel)

theorem row2260 : (packedStencil 3 2260).NamedBank := by
  have cert := CompactRows.cover3_2260
  exact Stencil.NamedBank.empty cert

theorem row802 : (packedStencil 3 802).NamedBank := by
  have cert := CompactRows.cover3_802
  exact SparsePlan.bank_fixed cert 135 (by decide +kernel) (by decide +kernel)

theorem row316 : (packedStencil 3 316).NamedBank := by
  have cert := CompactRows.cover3_316
  exact SparsePlan.bank_fixed cert 135 (by decide +kernel) (by decide +kernel)

theorem row154 : (packedStencil 3 154).NamedBank := by
  have cert := CompactRows.cover3_154
  exact SparsePlan.bank_fixed cert 135 (by decide +kernel) (by decide +kernel)

theorem row3163 : (packedStencil 3 3163).NamedBank := by
  have cert := CompactRows.cover3_3163
  have equal : beta1betaModes.m3163.bad = Sparsebeta1betaPlan196.bad3163 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan196.codes3163 Sparsebeta1betaPlan196.d3163
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan196.ok3163

theorem row5350 : (packedStencil 3 5350).NamedBank := by
  have cert := CompactRows.cover3_5350
  have equal : beta1betaModes.m5350.bad = Sparsebeta1betaPlan318.bad5350 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan318.codes5350 Sparsebeta1betaPlan318.d5350
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan318.ok5350

theorem row3892 : (packedStencil 3 3892).NamedBank := by
  have cert := CompactRows.cover3_3892
  have equal : beta1betaModes.m3892.bad = Sparsebeta1betaPlan266.bad3892 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan266.codes3892 Sparsebeta1betaPlan266.d3892
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan266.ok3892

theorem row4864 : (packedStencil 3 4864).NamedBank := by
  have cert := CompactRows.cover3_4864
  exact SparsePlan.bank_fixed cert 161 (by decide +kernel) (by decide +kernel)

def codes : List ℕ := [2314,856,370,208,2260,802,316,154,3163,5350,3892,4864]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row2314
  · exact row856
  · exact row370
  · exact row208
  · exact row2260
  · exact row802
  · exact row316
  · exact row154
  · exact row3163
  · exact row5350
  · exact row3892
  · exact row4864

end Seven.GateCore.beta1betaCompactBank36
