module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan41
public import Draft.Core.GateRowsData.alpha1betaRevModes
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read0
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read1
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read2
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read3
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read4
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.alpha1betaRevCompactBank11

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1351 : (packedStencil 10 1351).NamedBank := by
  have cert := CompactRows.cover10_1351
  have equal : alpha1betaRevModes.m1351.bad = Sparsealpha1betaRevPlan41.bad1351 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan41.codes1351 Sparsealpha1betaRevPlan41.d1351
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan41.ok1351

theorem row217 : (packedStencil 10 217).NamedBank := by
  have cert := CompactRows.cover10_217
  exact Stencil.NamedBank.empty cert

theorem row946 : (packedStencil 10 946).NamedBank := by
  have cert := CompactRows.cover10_946
  exact Stencil.NamedBank.empty cert

theorem row460 : (packedStencil 10 460).NamedBank := by
  have cert := CompactRows.cover10_460
  exact Stencil.NamedBank.empty cert

theorem row901 : (packedStencil 10 901).NamedBank := by
  have cert := CompactRows.cover10_901
  exact Stencil.NamedBank.empty cert

theorem row1630 : (packedStencil 10 1630).NamedBank := by
  have cert := CompactRows.cover10_1630
  exact Stencil.NamedBank.empty cert

theorem row415 : (packedStencil 10 415).NamedBank := by
  have cert := CompactRows.cover10_415
  exact Stencil.NamedBank.empty cert

theorem row1144 : (packedStencil 10 1144).NamedBank := by
  have cert := CompactRows.cover10_1144
  exact SparsePlan.bank_fixed cert 135 (by decide +kernel) (by decide +kernel)

theorem row658 : (packedStencil 10 658).NamedBank := by
  have cert := CompactRows.cover10_658
  exact SparsePlan.bank_fixed cert 193 (by decide +kernel) (by decide +kernel)

theorem row847 : (packedStencil 10 847).NamedBank := by
  have cert := CompactRows.cover10_847
  exact Stencil.NamedBank.empty cert

theorem row1576 : (packedStencil 10 1576).NamedBank := by
  have cert := CompactRows.cover10_1576
  exact SparsePlan.bank_fixed cert 11 (by decide +kernel) (by decide +kernel)

theorem row361 : (packedStencil 10 361).NamedBank := by
  have cert := CompactRows.cover10_361
  exact SparsePlan.bank_fixed cert 161 (by decide +kernel) (by decide +kernel)

def codes : List ℕ := [1351,217,946,460,901,1630,415,1144,658,847,1576,361]

theorem covered : ∀ w ∈ codes, (packedStencil 10 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1351
  · exact row217
  · exact row946
  · exact row460
  · exact row901
  · exact row1630
  · exact row415
  · exact row1144
  · exact row658
  · exact row847
  · exact row1576
  · exact row361

end Seven.GateCore.alpha1betaRevCompactBank11
