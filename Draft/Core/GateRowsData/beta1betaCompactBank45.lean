module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan0
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan1
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan112
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan198
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan246
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan298
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan4
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan48
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan50
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan9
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

namespace Seven.GateCore.beta1betaCompactBank45

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row832 : (packedStencil 3 832).NamedBank := by
  have cert := CompactRows.cover3_832
  have equal : beta1betaModes.m832.bad = Sparsebeta1betaPlan50.bad832 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan50.codes832 Sparsebeta1betaPlan50.d832
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan50.ok832

theorem row346 : (packedStencil 3 346).NamedBank := by
  have cert := CompactRows.cover3_346
  have equal : beta1betaModes.m346.bad = Sparsebeta1betaPlan9.bad346 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan9.codes346 Sparsebeta1betaPlan9.d346
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan9.ok346

theorem row184 : (packedStencil 3 184).NamedBank := by
  have cert := CompactRows.cover3_184
  exact SparsePlan.bank_fixed cert 13 (by decide +kernel) (by decide +kernel)

theorem row2236 : (packedStencil 3 2236).NamedBank := by
  have cert := CompactRows.cover3_2236
  have equal : beta1betaModes.m2236.bad = Sparsebeta1betaPlan112.bad2236 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan112.codes2236 Sparsebeta1betaPlan112.d2236
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan112.ok2236

theorem row778 : (packedStencil 3 778).NamedBank := by
  have cert := CompactRows.cover3_778
  have equal : beta1betaModes.m778.bad = Sparsebeta1betaPlan48.bad778 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan48.codes778 Sparsebeta1betaPlan48.d778
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan48.ok778

theorem row292 : (packedStencil 3 292).NamedBank := by
  have cert := CompactRows.cover3_292
  have equal : beta1betaModes.m292.bad = Sparsebeta1betaPlan4.bad292 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan4.codes292 Sparsebeta1betaPlan4.d292
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan4.ok292

theorem row130 : (packedStencil 3 130).NamedBank := by
  have cert := CompactRows.cover3_130
  have equal : beta1betaModes.m130.bad = Sparsebeta1betaPlan1.bad130 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan1.codes130 Sparsebeta1betaPlan1.d130
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan1.ok130

theorem row76 : (packedStencil 3 76).NamedBank := by
  have cert := CompactRows.cover3_76
  have equal : beta1betaModes.m76.bad = Sparsebeta1betaPlan0.bad76 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan0.codes76 Sparsebeta1betaPlan0.d76
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan0.ok76

theorem row5110 : (packedStencil 3 5110).NamedBank := by
  have cert := CompactRows.cover3_5110
  have equal : beta1betaModes.m5110.bad = Sparsebeta1betaPlan298.bad5110 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan298.codes5110 Sparsebeta1betaPlan298.d5110
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan298.ok5110

theorem row3652 : (packedStencil 3 3652).NamedBank := by
  have cert := CompactRows.cover3_3652
  have equal : beta1betaModes.m3652.bad = Sparsebeta1betaPlan246.bad3652 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan246.codes3652 Sparsebeta1betaPlan246.d3652
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan246.ok3652

theorem row4624 : (packedStencil 3 4624).NamedBank := by
  have cert := CompactRows.cover3_4624
  exact Stencil.NamedBank.empty cert

theorem row3166 : (packedStencil 3 3166).NamedBank := by
  have cert := CompactRows.cover3_3166
  have equal : beta1betaModes.m3166.bad = Sparsebeta1betaPlan198.bad3166 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan198.codes3166 Sparsebeta1betaPlan198.d3166
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan198.ok3166

def codes : List ℕ := [832,346,184,2236,778,292,130,76,5110,3652,4624,3166]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row832
  · exact row346
  · exact row184
  · exact row2236
  · exact row778
  · exact row292
  · exact row130
  · exact row76
  · exact row5110
  · exact row3652
  · exact row4624
  · exact row3166

end Seven.GateCore.beta1betaCompactBank45
