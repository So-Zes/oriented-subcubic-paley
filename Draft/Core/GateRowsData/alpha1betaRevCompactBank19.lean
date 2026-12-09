module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan2
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan32
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan43
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan9
public import Draft.Core.GateRowsData.alpha1betaRevModes
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read1
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read2
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read3
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read4
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel3Read0
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.alpha1betaRevCompactBank19

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row373 : (packedStencil 10 373).NamedBank := by
  have cert := CompactRows.cover10_373
  have equal : alpha1betaRevModes.m373.bad = Sparsealpha1betaRevPlan2.bad373 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan2.codes373 Sparsealpha1betaRevPlan2.d373
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan2.ok373

theorem row76 : (packedStencil 10 76).NamedBank := by
  have cert := CompactRows.cover10_76
  exact Stencil.NamedBank.empty cert

theorem row157 : (packedStencil 10 157).NamedBank := by
  have cert := CompactRows.cover10_157
  exact SparsePlan.bank_fixed cert 105 (by decide +kernel) (by decide +kernel)

theorem row1546 : (packedStencil 10 1546).NamedBank := by
  have cert := CompactRows.cover10_1546
  exact Stencil.NamedBank.empty cert

theorem row1060 : (packedStencil 10 1060).NamedBank := by
  have cert := CompactRows.cover10_1060
  have equal : alpha1betaRevModes.m1060.bad = Sparsealpha1betaRevPlan9.bad1060 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan9.codes1060 Sparsealpha1betaRevPlan9.d1060
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan9.ok1060

theorem row1789 : (packedStencil 10 1789).NamedBank := by
  have cert := CompactRows.cover10_1789
  have equal : alpha1betaRevModes.m1789.bad = Sparsealpha1betaRevPlan43.bad1789 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan43.codes1789 Sparsealpha1betaRevPlan43.d1789
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan43.ok1789

theorem row574 : (packedStencil 10 574).NamedBank := by
  have cert := CompactRows.cover10_574
  exact Stencil.NamedBank.empty cert

theorem row1303 : (packedStencil 10 1303).NamedBank := by
  have cert := CompactRows.cover10_1303
  have equal : alpha1betaRevModes.m1303.bad = Sparsealpha1betaRevPlan32.bad1303 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan32.codes1303 Sparsealpha1betaRevPlan32.d1303
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan32.ok1303

theorem row898 : (packedStencil 10 898).NamedBank := by
  have cert := CompactRows.cover10_898
  exact Stencil.NamedBank.empty cert

theorem row412 : (packedStencil 10 412).NamedBank := by
  have cert := CompactRows.cover10_412
  exact Stencil.NamedBank.empty cert

theorem row844 : (packedStencil 10 844).NamedBank := by
  have cert := CompactRows.cover10_844
  exact SparsePlan.bank_fixed cert 193 (by decide +kernel) (by decide +kernel)

theorem row1573 : (packedStencil 10 1573).NamedBank := by
  have cert := CompactRows.cover10_1573
  exact SparsePlan.bank_fixed cert 101 (by decide +kernel) (by decide +kernel)

def codes : List ℕ := [373,76,157,1546,1060,1789,574,1303,898,412,844,1573]

theorem covered : ∀ w ∈ codes, (packedStencil 10 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row373
  · exact row76
  · exact row157
  · exact row1546
  · exact row1060
  · exact row1789
  · exact row574
  · exact row1303
  · exact row898
  · exact row412
  · exact row844
  · exact row1573

end Seven.GateCore.alpha1betaRevCompactBank19
