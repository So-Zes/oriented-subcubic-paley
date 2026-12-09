module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan107
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan109
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan149
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan196
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan228
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan240
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan262
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan273
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan292
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan314
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan325
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan93
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read4
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank1

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1890 : (packedStencil 3 1890).NamedBank := by
  have cert := CompactRows.cover3_1890
  have equal : beta1betaModes.m1890.bad = Sparsebeta1betaPlan109.bad1890 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan109.codes1890 Sparsebeta1betaPlan109.d1890
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan109.ok1890

theorem row5400 : (packedStencil 3 5400).NamedBank := by
  have cert := CompactRows.cover3_5400
  have equal : beta1betaModes.m5400.bad = Sparsebeta1betaPlan325.bad5400 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan325.codes5400 Sparsebeta1betaPlan325.d5400
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan325.ok5400

theorem row3942 : (packedStencil 3 3942).NamedBank := by
  have cert := CompactRows.cover3_3942
  have equal : beta1betaModes.m3942.bad = Sparsebeta1betaPlan273.bad3942 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan273.codes3942 Sparsebeta1betaPlan273.d3942
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan273.ok3942

theorem row3456 : (packedStencil 3 3456).NamedBank := by
  have cert := CompactRows.cover3_3456
  have equal : beta1betaModes.m3456.bad = Sparsebeta1betaPlan240.bad3456 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan240.codes3456 Sparsebeta1betaPlan240.d3456
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan240.ok3456

theorem row5238 : (packedStencil 3 5238).NamedBank := by
  have cert := CompactRows.cover3_5238
  have equal : beta1betaModes.m5238.bad = Sparsebeta1betaPlan314.bad5238 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan314.codes5238 Sparsebeta1betaPlan314.d5238
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan314.ok5238

theorem row3780 : (packedStencil 3 3780).NamedBank := by
  have cert := CompactRows.cover3_3780
  have equal : beta1betaModes.m3780.bad = Sparsebeta1betaPlan262.bad3780 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan262.codes3780 Sparsebeta1betaPlan262.d3780
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan262.ok3780

theorem row4752 : (packedStencil 3 4752).NamedBank := by
  have cert := CompactRows.cover3_4752
  have equal : beta1betaModes.m4752.bad = Sparsebeta1betaPlan292.bad4752 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan292.codes4752 Sparsebeta1betaPlan292.d4752
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan292.ok4752

theorem row3294 : (packedStencil 3 3294).NamedBank := by
  have cert := CompactRows.cover3_3294
  have equal : beta1betaModes.m3294.bad = Sparsebeta1betaPlan228.bad3294 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan228.codes3294 Sparsebeta1betaPlan228.d3294
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan228.ok3294

theorem row1836 : (packedStencil 3 1836).NamedBank := by
  have cert := CompactRows.cover3_1836
  have equal : beta1betaModes.m1836.bad = Sparsebeta1betaPlan107.bad1836 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan107.codes1836 Sparsebeta1betaPlan107.d1836
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan107.ok1836

theorem row2808 : (packedStencil 3 2808).NamedBank := by
  have cert := CompactRows.cover3_2808
  have equal : beta1betaModes.m2808.bad = Sparsebeta1betaPlan149.bad2808 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan149.codes2808 Sparsebeta1betaPlan149.d2808
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan149.ok2808

theorem row1350 : (packedStencil 3 1350).NamedBank := by
  have cert := CompactRows.cover3_1350
  have equal : beta1betaModes.m1350.bad = Sparsebeta1betaPlan93.bad1350 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan93.codes1350 Sparsebeta1betaPlan93.d1350
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan93.ok1350

theorem row3132 : (packedStencil 3 3132).NamedBank := by
  have cert := CompactRows.cover3_3132
  have equal : beta1betaModes.m3132.bad = Sparsebeta1betaPlan196.bad3132 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan196.codes3132 Sparsebeta1betaPlan196.d3132
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan196.ok3132

def codes : List ℕ := [1890,5400,3942,3456,5238,3780,4752,3294,1836,2808,1350,3132]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1890
  · exact row5400
  · exact row3942
  · exact row3456
  · exact row5238
  · exact row3780
  · exact row4752
  · exact row3294
  · exact row1836
  · exact row2808
  · exact row1350
  · exact row3132

end Seven.GateCore.beta1betaCompactBank1
