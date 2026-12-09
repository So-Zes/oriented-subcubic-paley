module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan27
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan37
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan48
public import Draft.Core.GateRowsData.alpha1betaRevClass1813S2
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

namespace Seven.GateCore.alpha1betaRevCompactBank15

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1813 : (packedStencil 10 1813).NamedBank := by
  have cert := CompactRows.cover10_1813
  let rare : List ℕ := [2,66]
  have select : ∀ z : Fin (2^(packedStencil 10 1813).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 10 1813).kinds z.val.testBit ∉ rare := by decide +kernel
  have ordinary : SparsePlan.regularWords (packedStencil 10 1813).kinds rare alpha1betaRevModes.m1813.bad =
      Sparsealpha1betaRevPlan48.bad1813 := by decide +kernel
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which
    · apply alpha1betaRevClass1813S2.extension
      rw [which]
      decide +kernel
    · apply alpha1betaRevClass1813S2.extension
      rw [which]
      decide +kernel
  · exact ByClass.single (SparsePlan.regular_request Sparsealpha1betaRevPlan48.codes1813 Sparsealpha1betaRevPlan48.d1813
      (by decide +kernel) (by decide +kernel) ordinary Sparsealpha1betaRevPlan48.ok1813 (select z difficult))

theorem row598 : (packedStencil 10 598).NamedBank := by
  have cert := CompactRows.cover10_598
  exact SparsePlan.bank_fixed cert 193 (by decide +kernel) (by decide +kernel)

theorem row1327 : (packedStencil 10 1327).NamedBank := by
  have cert := CompactRows.cover10_1327
  have equal : alpha1betaRevModes.m1327.bad = Sparsealpha1betaRevPlan37.bad1327 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan37.codes1327 Sparsealpha1betaRevPlan37.d1327
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan37.ok1327

theorem row193 : (packedStencil 10 193).NamedBank := by
  have cert := CompactRows.cover10_193
  exact Stencil.NamedBank.empty cert

theorem row922 : (packedStencil 10 922).NamedBank := by
  have cert := CompactRows.cover10_922
  exact Stencil.NamedBank.empty cert

theorem row436 : (packedStencil 10 436).NamedBank := by
  have cert := CompactRows.cover10_436
  exact Stencil.NamedBank.empty cert

theorem row139 : (packedStencil 10 139).NamedBank := by
  have cert := CompactRows.cover10_139
  exact Stencil.NamedBank.empty cert

theorem row868 : (packedStencil 10 868).NamedBank := by
  have cert := CompactRows.cover10_868
  exact Stencil.NamedBank.empty cert

theorem row1597 : (packedStencil 10 1597).NamedBank := by
  have cert := CompactRows.cover10_1597
  exact SparsePlan.bank_fixed cert 13 (by decide +kernel) (by decide +kernel)

theorem row382 : (packedStencil 10 382).NamedBank := by
  have cert := CompactRows.cover10_382
  exact Stencil.NamedBank.empty cert

theorem row1111 : (packedStencil 10 1111).NamedBank := by
  have cert := CompactRows.cover10_1111
  have equal : alpha1betaRevModes.m1111.bad = Sparsealpha1betaRevPlan27.bad1111 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan27.codes1111 Sparsealpha1betaRevPlan27.d1111
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan27.ok1111

theorem row625 : (packedStencil 10 625).NamedBank := by
  have cert := CompactRows.cover10_625
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

def codes : List ℕ := [1813,598,1327,193,922,436,139,868,1597,382,1111,625]

theorem covered : ∀ w ∈ codes, (packedStencil 10 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1813
  · exact row598
  · exact row1327
  · exact row193
  · exact row922
  · exact row436
  · exact row139
  · exact row868
  · exact row1597
  · exact row382
  · exact row1111
  · exact row625

end Seven.GateCore.alpha1betaRevCompactBank15
