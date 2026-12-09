module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan197
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan245
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan297
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan54
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan8
public import Draft.Core.GateRowsData.beta1betaModesPart4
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

namespace Seven.GateCore.beta1betaCompactBank55

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row992 : (packedStencil 3 992).NamedBank := by
  have cert := CompactRows.cover3_992
  have equal : beta1betaModes.m992.bad = Sparsebeta1betaPlan54.bad992 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan54.codes992 Sparsebeta1betaPlan54.d992
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan54.ok992

theorem row2288 : (packedStencil 3 2288).NamedBank := by
  have cert := CompactRows.cover3_2288
  exact SparsePlan.bank_fixed cert 101 (by decide +kernel) (by decide +kernel)

theorem row830 : (packedStencil 3 830).NamedBank := by
  have cert := CompactRows.cover3_830
  exact Stencil.NamedBank.empty cert

theorem row344 : (packedStencil 3 344).NamedBank := by
  have cert := CompactRows.cover3_344
  have equal : beta1betaModes.m344.bad = Sparsebeta1betaPlan8.bad344 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan8.codes344 Sparsebeta1betaPlan8.d344
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan8.ok344

theorem row2234 : (packedStencil 3 2234).NamedBank := by
  have cert := CompactRows.cover3_2234
  exact SparsePlan.bank_fixed cert 169 (by decide +kernel) (by decide +kernel)

theorem row776 : (packedStencil 3 776).NamedBank := by
  have cert := CompactRows.cover3_776
  exact SparsePlan.bank_fixed cert 169 (by decide +kernel) (by decide +kernel)

theorem row290 : (packedStencil 3 290).NamedBank := by
  have cert := CompactRows.cover3_290
  exact SparsePlan.bank_fixed cert 101 (by decide +kernel) (by decide +kernel)

theorem row128 : (packedStencil 3 128).NamedBank := by
  have cert := CompactRows.cover3_128
  exact Stencil.NamedBank.empty cert

theorem row5108 : (packedStencil 3 5108).NamedBank := by
  have cert := CompactRows.cover3_5108
  have equal : beta1betaModes.m5108.bad = Sparsebeta1betaPlan297.bad5108 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan297.codes5108 Sparsebeta1betaPlan297.d5108
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan297.ok5108

theorem row3650 : (packedStencil 3 3650).NamedBank := by
  have cert := CompactRows.cover3_3650
  have equal : beta1betaModes.m3650.bad = Sparsebeta1betaPlan245.bad3650 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan245.codes3650 Sparsebeta1betaPlan245.d3650
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan245.ok3650

theorem row4622 : (packedStencil 3 4622).NamedBank := by
  have cert := CompactRows.cover3_4622
  exact SparsePlan.bank_fixed cert 227 (by decide +kernel) (by decide +kernel)

theorem row3164 : (packedStencil 3 3164).NamedBank := by
  have cert := CompactRows.cover3_3164
  have equal : beta1betaModes.m3164.bad = Sparsebeta1betaPlan197.bad3164 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan197.codes3164 Sparsebeta1betaPlan197.d3164
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan197.ok3164

def codes : List ℕ := [992,2288,830,344,2234,776,290,128,5108,3650,4622,3164]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row992
  · exact row2288
  · exact row830
  · exact row344
  · exact row2234
  · exact row776
  · exact row290
  · exact row128
  · exact row5108
  · exact row3650
  · exact row4622
  · exact row3164

end Seven.GateCore.beta1betaCompactBank55
