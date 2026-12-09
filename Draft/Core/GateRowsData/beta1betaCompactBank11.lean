module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan105
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan139
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan147
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan194
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan215
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan81
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan91
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan99
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read1
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read4
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank11

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1812 : (packedStencil 3 1812).NamedBank := by
  have cert := CompactRows.cover3_1812
  have equal : beta1betaModes.m1812.bad = Sparsebeta1betaPlan105.bad1812 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan105.codes1812 Sparsebeta1betaPlan105.d1812
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan105.ok1812

theorem row2784 : (packedStencil 3 2784).NamedBank := by
  have cert := CompactRows.cover3_2784
  have equal : beta1betaModes.m2784.bad = Sparsebeta1betaPlan147.bad2784 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan147.codes2784 Sparsebeta1betaPlan147.d2784
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan147.ok2784

theorem row1326 : (packedStencil 3 1326).NamedBank := by
  have cert := CompactRows.cover3_1326
  have equal : beta1betaModes.m1326.bad = Sparsebeta1betaPlan91.bad1326 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan91.codes1326 Sparsebeta1betaPlan91.d1326
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan91.ok1326

theorem row4566 : (packedStencil 3 4566).NamedBank := by
  have cert := CompactRows.cover3_4566
  exact SparsePlan.bank_fixed cert 227 (by decide +kernel) (by decide +kernel)

theorem row3108 : (packedStencil 3 3108).NamedBank := by
  have cert := CompactRows.cover3_3108
  have equal : beta1betaModes.m3108.bad = Sparsebeta1betaPlan194.bad3108 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan194.codes3108 Sparsebeta1betaPlan194.d3108
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan194.ok3108

theorem row1650 : (packedStencil 3 1650).NamedBank := by
  have cert := CompactRows.cover3_1650
  exact SparsePlan.bank_fixed cert 9 (by decide +kernel) (by decide +kernel)

theorem row2622 : (packedStencil 3 2622).NamedBank := by
  have cert := CompactRows.cover3_2622
  have equal : beta1betaModes.m2622.bad = Sparsebeta1betaPlan139.bad2622 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan139.codes2622 Sparsebeta1betaPlan139.d2622
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan139.ok2622

theorem row1164 : (packedStencil 3 1164).NamedBank := by
  have cert := CompactRows.cover3_1164
  have equal : beta1betaModes.m1164.bad = Sparsebeta1betaPlan81.bad1164 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan81.codes1164 Sparsebeta1betaPlan81.d1164
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan81.ok1164

theorem row4674 : (packedStencil 3 4674).NamedBank := by
  have cert := CompactRows.cover3_4674
  exact SparsePlan.bank_fixed cert 227 (by decide +kernel) (by decide +kernel)

theorem row3216 : (packedStencil 3 3216).NamedBank := by
  have cert := CompactRows.cover3_3216
  have equal : beta1betaModes.m3216.bad = Sparsebeta1betaPlan215.bad3216 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan215.codes3216 Sparsebeta1betaPlan215.d3216
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan215.ok3216

theorem row1758 : (packedStencil 3 1758).NamedBank := by
  have cert := CompactRows.cover3_1758
  have equal : beta1betaModes.m1758.bad = Sparsebeta1betaPlan99.bad1758 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan99.codes1758 Sparsebeta1betaPlan99.d1758
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan99.ok1758

theorem row2730 : (packedStencil 3 2730).NamedBank := by
  have cert := CompactRows.cover3_2730
  exact SparsePlan.bank_fixed cert 193 (by decide +kernel) (by decide +kernel)

def codes : List ℕ := [1812,2784,1326,4566,3108,1650,2622,1164,4674,3216,1758,2730]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1812
  · exact row2784
  · exact row1326
  · exact row4566
  · exact row3108
  · exact row1650
  · exact row2622
  · exact row1164
  · exact row4674
  · exact row3216
  · exact row1758
  · exact row2730

end Seven.GateCore.beta1betaCompactBank11
