module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan10
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan127
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan142
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan180
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan42
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan50
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan67
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan84
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan95
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan98
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read1
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read1
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
public import Draft.Core.GateFlatDecide
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank39

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1732 : (packedStencil 3 1732).NamedBank := by
  have cert := CompactRows.cover3_1732
  have equal : beta1betaModes.m1732.bad = Sparsebeta1betaPlan98.bad1732 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan98.codes1732 Sparsebeta1betaPlan98.d1732
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan98.ok1732

theorem row2704 : (packedStencil 3 2704).NamedBank := by
  have cert := CompactRows.cover3_2704
  have equal : beta1betaModes.m2704.bad = Sparsebeta1betaPlan142.bad2704 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan142.codes2704 Sparsebeta1betaPlan142.d2704
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan142.ok2704

theorem row1246 : (packedStencil 3 1246).NamedBank := by
  have cert := CompactRows.cover3_1246
  have equal : beta1betaModes.m1246.bad = Sparsebeta1betaPlan84.bad1246 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan84.codes1246 Sparsebeta1betaPlan84.d1246
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan84.ok1246

theorem row2299 : (packedStencil 3 2299).NamedBank := by
  have cert := CompactRows.cover3_2299
  exact Stencil.NamedBank.empty cert

theorem row4486 : (packedStencil 3 4486).NamedBank := by
  have cert := CompactRows.cover3_4486
  exact SparsePlan.bank_fixed cert 227 (by flat_decide) (by flat_decide)

theorem row841 : (packedStencil 3 841).NamedBank := by
  have cert := CompactRows.cover3_841
  have equal : beta1betaModes.m841.bad = Sparsebeta1betaPlan50.bad841 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan50.codes841 Sparsebeta1betaPlan50.d841
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan50.ok841

theorem row3028 : (packedStencil 3 3028).NamedBank := by
  have cert := CompactRows.cover3_3028
  have equal : beta1betaModes.m3028.bad = Sparsebeta1betaPlan180.bad3028 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan180.codes3028 Sparsebeta1betaPlan180.d3028
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan180.ok3028

theorem row1570 : (packedStencil 3 1570).NamedBank := by
  have cert := CompactRows.cover3_1570
  have equal : beta1betaModes.m1570.bad = Sparsebeta1betaPlan95.bad1570 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan95.codes1570 Sparsebeta1betaPlan95.d1570
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan95.ok1570

theorem row355 : (packedStencil 3 355).NamedBank := by
  have cert := CompactRows.cover3_355
  have equal : beta1betaModes.m355.bad = Sparsebeta1betaPlan10.bad355 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan10.codes355 Sparsebeta1betaPlan10.d355
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan10.ok355

theorem row2542 : (packedStencil 3 2542).NamedBank := by
  have cert := CompactRows.cover3_2542
  have equal : beta1betaModes.m2542.bad = Sparsebeta1betaPlan127.bad2542 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan127.codes2542 Sparsebeta1betaPlan127.d2542
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan127.ok2542

theorem row1084 : (packedStencil 3 1084).NamedBank := by
  have cert := CompactRows.cover3_1084
  have equal : beta1betaModes.m1084.bad = Sparsebeta1betaPlan67.bad1084 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan67.codes1084 Sparsebeta1betaPlan67.d1084
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan67.ok1084

theorem row598 : (packedStencil 3 598).NamedBank := by
  have cert := CompactRows.cover3_598
  have equal : beta1betaModes.m598.bad = Sparsebeta1betaPlan42.bad598 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan42.codes598 Sparsebeta1betaPlan42.d598
    (by flat_decide) (by flat_decide) Sparsebeta1betaPlan42.ok598

def codes : List ℕ := [1732,2704,1246,2299,4486,841,3028,1570,355,2542,1084,598]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1732
  · exact row2704
  · exact row1246
  · exact row2299
  · exact row4486
  · exact row841
  · exact row3028
  · exact row1570
  · exact row355
  · exact row2542
  · exact row1084
  · exact row598

end Seven.GateCore.beta1betaCompactBank39
