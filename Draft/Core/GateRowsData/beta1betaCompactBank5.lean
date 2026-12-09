module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan134
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan187
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan216
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan255
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan282
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan307
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan75
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan85
public import Draft.Core.GateRowsData.beta1betaModesPart0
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

namespace Seven.GateCore.beta1betaCompactBank5

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row5166 : (packedStencil 3 5166).NamedBank := by
  have cert := CompactRows.cover3_5166
  have equal : beta1betaModes.m5166.bad = Sparsebeta1betaPlan307.bad5166 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan307.codes5166 Sparsebeta1betaPlan307.d5166
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan307.ok5166

theorem row3708 : (packedStencil 3 3708).NamedBank := by
  have cert := CompactRows.cover3_3708
  have equal : beta1betaModes.m3708.bad = Sparsebeta1betaPlan255.bad3708 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan255.codes3708 Sparsebeta1betaPlan255.d3708
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan255.ok3708

theorem row4680 : (packedStencil 3 4680).NamedBank := by
  have cert := CompactRows.cover3_4680
  exact SparsePlan.bank_fixed cert 105 (by decide +kernel) (by decide +kernel)

theorem row3222 : (packedStencil 3 3222).NamedBank := by
  have cert := CompactRows.cover3_3222
  have equal : beta1betaModes.m3222.bad = Sparsebeta1betaPlan216.bad3222 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan216.codes3222 Sparsebeta1betaPlan216.d3222
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan216.ok3222

theorem row1764 : (packedStencil 3 1764).NamedBank := by
  have cert := CompactRows.cover3_1764
  exact SparsePlan.bank_fixed cert 45 (by decide +kernel) (by decide +kernel)

theorem row2736 : (packedStencil 3 2736).NamedBank := by
  have cert := CompactRows.cover3_2736
  exact SparsePlan.bank_fixed cert 193 (by decide +kernel) (by decide +kernel)

theorem row1278 : (packedStencil 3 1278).NamedBank := by
  have cert := CompactRows.cover3_1278
  have equal : beta1betaModes.m1278.bad = Sparsebeta1betaPlan85.bad1278 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan85.codes1278 Sparsebeta1betaPlan85.d1278
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan85.ok1278

theorem row4518 : (packedStencil 3 4518).NamedBank := by
  have cert := CompactRows.cover3_4518
  have equal : beta1betaModes.m4518.bad = Sparsebeta1betaPlan282.bad4518 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan282.codes4518 Sparsebeta1betaPlan282.d4518
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan282.ok4518

theorem row3060 : (packedStencil 3 3060).NamedBank := by
  have cert := CompactRows.cover3_3060
  have equal : beta1betaModes.m3060.bad = Sparsebeta1betaPlan187.bad3060 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan187.codes3060 Sparsebeta1betaPlan187.d3060
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan187.ok3060

theorem row1602 : (packedStencil 3 1602).NamedBank := by
  have cert := CompactRows.cover3_1602
  exact SparsePlan.bank_fixed cert 45 (by decide +kernel) (by decide +kernel)

theorem row2574 : (packedStencil 3 2574).NamedBank := by
  have cert := CompactRows.cover3_2574
  have equal : beta1betaModes.m2574.bad = Sparsebeta1betaPlan134.bad2574 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan134.codes2574 Sparsebeta1betaPlan134.d2574
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan134.ok2574

theorem row1116 : (packedStencil 3 1116).NamedBank := by
  have cert := CompactRows.cover3_1116
  have equal : beta1betaModes.m1116.bad = Sparsebeta1betaPlan75.bad1116 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan75.codes1116 Sparsebeta1betaPlan75.d1116
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan75.ok1116

def codes : List ℕ := [5166,3708,4680,3222,1764,2736,1278,4518,3060,1602,2574,1116]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row5166
  · exact row3708
  · exact row4680
  · exact row3222
  · exact row1764
  · exact row2736
  · exact row1278
  · exact row4518
  · exact row3060
  · exact row1602
  · exact row2574
  · exact row1116

end Seven.GateCore.beta1betaCompactBank5
