module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan22
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan3
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan5
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan9
public import Draft.Core.GateRowsData.alpha1betaRevModes
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read0
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read1
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read2
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read3
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read4
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel2Read0
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.alpha1betaRevCompactBank8

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row123 : (packedStencil 10 123).NamedBank := by
  have cert := CompactRows.cover10_123
  exact Stencil.NamedBank.empty cert

theorem row852 : (packedStencil 10 852).NamedBank := by
  have cert := CompactRows.cover10_852
  exact SparsePlan.bank_fixed cert 67 (by decide +kernel) (by decide +kernel)

theorem row1581 : (packedStencil 10 1581).NamedBank := by
  have cert := CompactRows.cover10_1581
  exact SparsePlan.bank_fixed cert 13 (by decide +kernel) (by decide +kernel)

theorem row366 : (packedStencil 10 366).NamedBank := by
  have cert := CompactRows.cover10_366
  exact SparsePlan.bank_fixed cert 193 (by decide +kernel) (by decide +kernel)

theorem row1095 : (packedStencil 10 1095).NamedBank := by
  have cert := CompactRows.cover10_1095
  have equal : alpha1betaRevModes.m1095.bad = Sparsealpha1betaRevPlan22.bad1095 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan22.codes1095 Sparsealpha1betaRevPlan22.d1095
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan22.ok1095

theorem row609 : (packedStencil 10 609).NamedBank := by
  have cert := CompactRows.cover10_609
  have equal : alpha1betaRevModes.m609.bad = Sparsealpha1betaRevPlan5.bad609 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan5.codes609 Sparsealpha1betaRevPlan5.d609
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan5.ok609

theorem row204 : (packedStencil 10 204).NamedBank := by
  have cert := CompactRows.cover10_204
  exact Stencil.NamedBank.empty cert

theorem row150 : (packedStencil 10 150).NamedBank := by
  have cert := CompactRows.cover10_150
  exact Stencil.NamedBank.empty cert

theorem row879 : (packedStencil 10 879).NamedBank := by
  have cert := CompactRows.cover10_879
  have equal : alpha1betaRevModes.m879.bad = Sparsealpha1betaRevPlan9.bad879 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan9.codes879 Sparsealpha1betaRevPlan9.d879
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan9.ok879

theorem row393 : (packedStencil 10 393).NamedBank := by
  have cert := CompactRows.cover10_393
  have equal : alpha1betaRevModes.m393.bad = Sparsealpha1betaRevPlan3.bad393 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan3.codes393 Sparsealpha1betaRevPlan3.d393
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan3.ok393

theorem row105 : (packedStencil 10 105).NamedBank := by
  have cert := CompactRows.cover10_105
  exact Stencil.NamedBank.empty cert

theorem row834 : (packedStencil 10 834).NamedBank := by
  have cert := CompactRows.cover10_834
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [123,852,1581,366,1095,609,204,150,879,393,105,834]

theorem covered : ∀ w ∈ codes, (packedStencil 10 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row123
  · exact row852
  · exact row1581
  · exact row366
  · exact row1095
  · exact row609
  · exact row204
  · exact row150
  · exact row879
  · exact row393
  · exact row105
  · exact row834

end Seven.GateCore.alpha1betaRevCompactBank8
