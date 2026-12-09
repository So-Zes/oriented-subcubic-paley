module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan30
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan39
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan43
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan6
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

namespace Seven.GateCore.alpha1betaRevCompactBank4

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1335 : (packedStencil 10 1335).NamedBank := by
  have cert := CompactRows.cover10_1335
  have equal : alpha1betaRevModes.m1335.bad = Sparsealpha1betaRevPlan39.bad1335 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan39.codes1335 Sparsealpha1betaRevPlan39.d1335
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan39.ok1335

theorem row201 : (packedStencil 10 201).NamedBank := by
  have cert := CompactRows.cover10_201
  exact SparsePlan.bank_fixed cert 169 (by decide +kernel) (by decide +kernel)

theorem row930 : (packedStencil 10 930).NamedBank := by
  have cert := CompactRows.cover10_930
  exact Stencil.NamedBank.empty cert

theorem row444 : (packedStencil 10 444).NamedBank := by
  have cert := CompactRows.cover10_444
  exact Stencil.NamedBank.empty cert

theorem row876 : (packedStencil 10 876).NamedBank := by
  have cert := CompactRows.cover10_876
  exact SparsePlan.bank_fixed cert 13 (by decide +kernel) (by decide +kernel)

theorem row1605 : (packedStencil 10 1605).NamedBank := by
  have cert := CompactRows.cover10_1605
  have equal : alpha1betaRevModes.m1605.bad = Sparsealpha1betaRevPlan43.bad1605 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan43.codes1605 Sparsealpha1betaRevPlan43.d1605
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan43.ok1605

theorem row390 : (packedStencil 10 390).NamedBank := by
  have cert := CompactRows.cover10_390
  exact SparsePlan.bank_fixed cert 135 (by decide +kernel) (by decide +kernel)

theorem row1119 : (packedStencil 10 1119).NamedBank := by
  have cert := CompactRows.cover10_1119
  have equal : alpha1betaRevModes.m1119.bad = Sparsealpha1betaRevPlan30.bad1119 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan30.codes1119 Sparsealpha1betaRevPlan30.d1119
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan30.ok1119

theorem row633 : (packedStencil 10 633).NamedBank := by
  have cert := CompactRows.cover10_633
  have equal : alpha1betaRevModes.m633.bad = Sparsealpha1betaRevPlan6.bad633 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan6.codes633 Sparsealpha1betaRevPlan6.d633
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan6.ok633

theorem row228 : (packedStencil 10 228).NamedBank := by
  have cert := CompactRows.cover10_228
  exact Stencil.NamedBank.empty cert

theorem row831 : (packedStencil 10 831).NamedBank := by
  have cert := CompactRows.cover10_831
  exact Stencil.NamedBank.empty cert

theorem row1560 : (packedStencil 10 1560).NamedBank := by
  have cert := CompactRows.cover10_1560
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [1335,201,930,444,876,1605,390,1119,633,228,831,1560]

theorem covered : ∀ w ∈ codes, (packedStencil 10 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1335
  · exact row201
  · exact row930
  · exact row444
  · exact row876
  · exact row1605
  · exact row390
  · exact row1119
  · exact row633
  · exact row228
  · exact row831
  · exact row1560

end Seven.GateCore.alpha1betaRevCompactBank4
