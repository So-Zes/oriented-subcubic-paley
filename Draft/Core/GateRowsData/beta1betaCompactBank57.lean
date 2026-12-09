module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan11
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan113
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan117
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan36
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan50
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan54
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read1
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read1
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank57

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1490 : (packedStencil 3 1490).NamedBank := by
  have cert := CompactRows.cover3_1490
  exact SparsePlan.bank_fixed cert 45 (by decide +kernel) (by decide +kernel)

theorem row2462 : (packedStencil 3 2462).NamedBank := by
  have cert := CompactRows.cover3_2462
  have equal : beta1betaModes.m2462.bad = Sparsebeta1betaPlan117.bad2462 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan117.codes2462 Sparsebeta1betaPlan117.d2462
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan117.ok2462

theorem row1004 : (packedStencil 3 1004).NamedBank := by
  have cert := CompactRows.cover3_1004
  have equal : beta1betaModes.m1004.bad = Sparsebeta1betaPlan54.bad1004 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan54.codes1004 Sparsebeta1betaPlan54.d1004
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan54.ok1004

theorem row518 : (packedStencil 3 518).NamedBank := by
  have cert := CompactRows.cover3_518
  have equal : beta1betaModes.m518.bad = Sparsebeta1betaPlan36.bad518 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan36.codes518 Sparsebeta1betaPlan36.d518
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan36.ok518

theorem row2300 : (packedStencil 3 2300).NamedBank := by
  have cert := CompactRows.cover3_2300
  have equal : beta1betaModes.m2300.bad = Sparsebeta1betaPlan113.bad2300 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan113.codes2300 Sparsebeta1betaPlan113.d2300
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan113.ok2300

theorem row842 : (packedStencil 3 842).NamedBank := by
  have cert := CompactRows.cover3_842
  have equal : beta1betaModes.m842.bad = Sparsebeta1betaPlan50.bad842 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan50.codes842 Sparsebeta1betaPlan50.d842
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan50.ok842

theorem row356 : (packedStencil 3 356).NamedBank := by
  have cert := CompactRows.cover3_356
  have equal : beta1betaModes.m356.bad = Sparsebeta1betaPlan11.bad356 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan11.codes356 Sparsebeta1betaPlan11.d356
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan11.ok356

theorem row194 : (packedStencil 3 194).NamedBank := by
  have cert := CompactRows.cover3_194
  exact SparsePlan.bank_fixed cert 13 (by decide +kernel) (by decide +kernel)

theorem row2246 : (packedStencil 3 2246).NamedBank := by
  have cert := CompactRows.cover3_2246
  exact SparsePlan.bank_fixed cert 227 (by decide +kernel) (by decide +kernel)

theorem row788 : (packedStencil 3 788).NamedBank := by
  have cert := CompactRows.cover3_788
  exact SparsePlan.bank_fixed cert 101 (by decide +kernel) (by decide +kernel)

theorem row302 : (packedStencil 3 302).NamedBank := by
  have cert := CompactRows.cover3_302
  exact SparsePlan.bank_fixed cert 203 (by decide +kernel) (by decide +kernel)

theorem row140 : (packedStencil 3 140).NamedBank := by
  have cert := CompactRows.cover3_140
  exact SparsePlan.bank_fixed cert 101 (by decide +kernel) (by decide +kernel)

def codes : List ℕ := [1490,2462,1004,518,2300,842,356,194,2246,788,302,140]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1490
  · exact row2462
  · exact row1004
  · exact row518
  · exact row2300
  · exact row842
  · exact row356
  · exact row194
  · exact row2246
  · exact row788
  · exact row302
  · exact row140

end Seven.GateCore.beta1betaCompactBank57
