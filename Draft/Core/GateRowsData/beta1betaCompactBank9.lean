module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading3
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan208
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan218
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan230
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan242
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan263
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan275
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan292
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan295
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan315
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan327
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read4
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank9

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row3243 : (packedStencil 3 3243).NamedBank := by
  have cert := CompactRows.cover3_3243
  have equal : beta1betaModes.m3243.bad = Sparsebeta1betaPlan218.bad3243 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan218.codes3243 Sparsebeta1betaPlan218.d3243
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan218.ok3243

theorem row5430 : (packedStencil 3 5430).NamedBank := by
  have cert := CompactRows.cover3_5430
  have equal : beta1betaModes.m5430.bad = Sparsebeta1betaPlan327.bad5430 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan327.codes5430 Sparsebeta1betaPlan327.d5430
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan327.ok5430

theorem row3972 : (packedStencil 3 3972).NamedBank := by
  have cert := CompactRows.cover3_3972
  have equal : beta1betaModes.m3972.bad = Sparsebeta1betaPlan275.bad3972 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan275.codes3972 Sparsebeta1betaPlan275.d3972
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan275.ok3972

theorem row4944 : (packedStencil 3 4944).NamedBank := by
  have cert := CompactRows.cover3_4944
  have equal : beta1betaModes.m4944.bad = Sparsebeta1betaPlan295.bad4944 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan295.codes4944 Sparsebeta1betaPlan295.d4944
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan295.ok4944

theorem row3486 : (packedStencil 3 3486).NamedBank := by
  have cert := CompactRows.cover3_3486
  have equal : beta1betaModes.m3486.bad = Sparsebeta1betaPlan242.bad3486 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan242.codes3486 Sparsebeta1betaPlan242.d3486
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan242.ok3486

theorem row2028 : (packedStencil 3 2028).NamedBank := by
  have cert := CompactRows.cover3_2028
  exact Stencil.NamedBank.empty cert

theorem row5268 : (packedStencil 3 5268).NamedBank := by
  have cert := CompactRows.cover3_5268
  have equal : beta1betaModes.m5268.bad = Sparsebeta1betaPlan315.bad5268 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan315.codes5268 Sparsebeta1betaPlan315.d5268
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan315.ok5268

theorem row3810 : (packedStencil 3 3810).NamedBank := by
  have cert := CompactRows.cover3_3810
  have equal : beta1betaModes.m3810.bad = Sparsebeta1betaPlan263.bad3810 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan263.codes3810 Sparsebeta1betaPlan263.d3810
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan263.ok3810

theorem row4782 : (packedStencil 3 4782).NamedBank := by
  have cert := CompactRows.cover3_4782
  have equal : beta1betaModes.m4782.bad = Sparsebeta1betaPlan292.bad4782 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan292.codes4782 Sparsebeta1betaPlan292.d4782
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan292.ok4782

theorem row3324 : (packedStencil 3 3324).NamedBank := by
  have cert := CompactRows.cover3_3324
  have equal : beta1betaModes.m3324.bad = Sparsebeta1betaPlan230.bad3324 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan230.codes3324 Sparsebeta1betaPlan230.d3324
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan230.ok3324

theorem row1866 : (packedStencil 3 1866).NamedBank := by
  have cert := CompactRows.cover3_1866
  exact Stencil.NamedBank.empty cert

theorem row3189 : (packedStencil 3 3189).NamedBank := by
  have cert := CompactRows.cover3_3189
  have equal : beta1betaModes.m3189.bad = Sparsebeta1betaPlan208.bad3189 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan208.codes3189 Sparsebeta1betaPlan208.d3189
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan208.ok3189

def codes : List ℕ := [3243,5430,3972,4944,3486,2028,5268,3810,4782,3324,1866,3189]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row3243
  · exact row5430
  · exact row3972
  · exact row4944
  · exact row3486
  · exact row2028
  · exact row5268
  · exact row3810
  · exact row4782
  · exact row3324
  · exact row1866
  · exact row3189

end Seven.GateCore.beta1betaCompactBank9
