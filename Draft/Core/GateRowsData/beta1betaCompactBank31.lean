module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.BetaScalarReading3
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan101
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan135
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan143
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan157
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan190
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan252
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan304
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan77
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan87
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan96
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read1
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read4
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank31

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1792 : (packedStencil 3 1792).NamedBank := by
  have cert := CompactRows.cover3_1792
  have equal : beta1betaModes.m1792.bad = Sparsebeta1betaPlan101.bad1792 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan101.codes1792 Sparsebeta1betaPlan101.d1792
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan101.ok1792

theorem row2764 : (packedStencil 3 2764).NamedBank := by
  have cert := CompactRows.cover3_2764
  have equal : beta1betaModes.m2764.bad = Sparsebeta1betaPlan143.bad2764 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan143.codes2764 Sparsebeta1betaPlan143.d2764
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan143.ok2764

theorem row1306 : (packedStencil 3 1306).NamedBank := by
  have cert := CompactRows.cover3_1306
  have equal : beta1betaModes.m1306.bad = Sparsebeta1betaPlan87.bad1306 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan87.codes1306 Sparsebeta1betaPlan87.d1306
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan87.ok1306

theorem row4546 : (packedStencil 3 4546).NamedBank := by
  have cert := CompactRows.cover3_4546
  exact SparsePlan.bank_fixed cert 9 (by decide +kernel) (by decide +kernel)

theorem row3088 : (packedStencil 3 3088).NamedBank := by
  have cert := CompactRows.cover3_3088
  have equal : beta1betaModes.m3088.bad = Sparsebeta1betaPlan190.bad3088 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan190.codes3088 Sparsebeta1betaPlan190.d3088
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan190.ok3088

theorem row1630 : (packedStencil 3 1630).NamedBank := by
  have cert := CompactRows.cover3_1630
  have equal : beta1betaModes.m1630.bad = Sparsebeta1betaPlan96.bad1630 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan96.codes1630 Sparsebeta1betaPlan96.d1630
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan96.ok1630

theorem row2602 : (packedStencil 3 2602).NamedBank := by
  have cert := CompactRows.cover3_2602
  have equal : beta1betaModes.m2602.bad = Sparsebeta1betaPlan135.bad2602 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan135.codes2602 Sparsebeta1betaPlan135.d2602
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan135.ok2602

theorem row1144 : (packedStencil 3 1144).NamedBank := by
  have cert := CompactRows.cover3_1144
  have equal : beta1betaModes.m1144.bad = Sparsebeta1betaPlan77.bad1144 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan77.codes1144 Sparsebeta1betaPlan77.d1144
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan77.ok1144

theorem row2953 : (packedStencil 3 2953).NamedBank := by
  have cert := CompactRows.cover3_2953
  have equal : beta1betaModes.m2953.bad = Sparsebeta1betaPlan157.bad2953 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan157.codes2953 Sparsebeta1betaPlan157.d2953
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan157.ok2953

theorem row5140 : (packedStencil 3 5140).NamedBank := by
  have cert := CompactRows.cover3_5140
  have equal : beta1betaModes.m5140.bad = Sparsebeta1betaPlan304.bad5140 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan304.codes5140 Sparsebeta1betaPlan304.d5140
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan304.ok5140

theorem row3682 : (packedStencil 3 3682).NamedBank := by
  have cert := CompactRows.cover3_3682
  have equal : beta1betaModes.m3682.bad = Sparsebeta1betaPlan252.bad3682 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan252.codes3682 Sparsebeta1betaPlan252.d3682
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan252.ok3682

theorem row2467 : (packedStencil 3 2467).NamedBank := by
  have cert := CompactRows.cover3_2467
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [1792,2764,1306,4546,3088,1630,2602,1144,2953,5140,3682,2467]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1792
  · exact row2764
  · exact row1306
  · exact row4546
  · exact row3088
  · exact row1630
  · exact row2602
  · exact row1144
  · exact row2953
  · exact row5140
  · exact row3682
  · exact row2467

end Seven.GateCore.beta1betaCompactBank31
