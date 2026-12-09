module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan11
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan34
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan45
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

namespace Seven.GateCore.alpha1betaRevCompactBank7

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row438 : (packedStencil 10 438).NamedBank := by
  have cert := CompactRows.cover10_438
  exact Stencil.NamedBank.empty cert

theorem row222 : (packedStencil 10 222).NamedBank := by
  have cert := CompactRows.cover10_222
  exact Stencil.NamedBank.empty cert

theorem row825 : (packedStencil 10 825).NamedBank := by
  have cert := CompactRows.cover10_825
  exact Stencil.NamedBank.empty cert

theorem row1554 : (packedStencil 10 1554).NamedBank := by
  have cert := CompactRows.cover10_1554
  exact Stencil.NamedBank.empty cert

theorem row339 : (packedStencil 10 339).NamedBank := by
  have cert := CompactRows.cover10_339
  exact SparsePlan.bank_fixed cert 161 (by decide +kernel) (by decide +kernel)

theorem row1068 : (packedStencil 10 1068).NamedBank := by
  have cert := CompactRows.cover10_1068
  have equal : alpha1betaRevModes.m1068.bad = Sparsealpha1betaRevPlan11.bad1068 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan11.codes1068 Sparsealpha1betaRevPlan11.d1068
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan11.ok1068

theorem row1797 : (packedStencil 10 1797).NamedBank := by
  have cert := CompactRows.cover10_1797
  have equal : alpha1betaRevModes.m1797.bad = Sparsealpha1betaRevPlan45.bad1797 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan45.codes1797 Sparsealpha1betaRevPlan45.d1797
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan45.ok1797

theorem row582 : (packedStencil 10 582).NamedBank := by
  have cert := CompactRows.cover10_582
  exact SparsePlan.bank_fixed cert 203 (by decide +kernel) (by decide +kernel)

theorem row1311 : (packedStencil 10 1311).NamedBank := by
  have cert := CompactRows.cover10_1311
  have equal : alpha1betaRevModes.m1311.bad = Sparsealpha1betaRevPlan34.bad1311 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan34.codes1311 Sparsealpha1betaRevPlan34.d1311
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan34.ok1311

theorem row177 : (packedStencil 10 177).NamedBank := by
  have cert := CompactRows.cover10_177
  exact Stencil.NamedBank.empty cert

theorem row906 : (packedStencil 10 906).NamedBank := by
  have cert := CompactRows.cover10_906
  exact Stencil.NamedBank.empty cert

theorem row420 : (packedStencil 10 420).NamedBank := by
  have cert := CompactRows.cover10_420
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [438,222,825,1554,339,1068,1797,582,1311,177,906,420]

theorem covered : ∀ w ∈ codes, (packedStencil 10 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row438
  · exact row222
  · exact row825
  · exact row1554
  · exact row339
  · exact row1068
  · exact row1797
  · exact row582
  · exact row1311
  · exact row177
  · exact row906
  · exact row420

end Seven.GateCore.alpha1betaRevCompactBank7
