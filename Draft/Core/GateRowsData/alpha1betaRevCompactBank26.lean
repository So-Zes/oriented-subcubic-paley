module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan16
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan4
public import Draft.Core.GateRowsData.alpha1betaRevClass599S13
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

namespace Seven.GateCore.alpha1betaRevCompactBank26

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1058 : (packedStencil 10 1058).NamedBank := by
  have cert := CompactRows.cover10_1058
  exact SparsePlan.bank_fixed cert 67 (by decide +kernel) (by decide +kernel)

theorem row1787 : (packedStencil 10 1787).NamedBank := by
  have cert := CompactRows.cover10_1787
  exact SparsePlan.bank_fixed cert 67 (by decide +kernel) (by decide +kernel)

theorem row572 : (packedStencil 10 572).NamedBank := by
  have cert := CompactRows.cover10_572
  exact Stencil.NamedBank.empty cert

theorem row1301 : (packedStencil 10 1301).NamedBank := by
  have cert := CompactRows.cover10_1301
  exact SparsePlan.bank_fixed cert 67 (by decide +kernel) (by decide +kernel)

theorem row896 : (packedStencil 10 896).NamedBank := by
  have cert := CompactRows.cover10_896
  exact Stencil.NamedBank.empty cert

theorem row410 : (packedStencil 10 410).NamedBank := by
  have cert := CompactRows.cover10_410
  exact Stencil.NamedBank.empty cert

theorem row113 : (packedStencil 10 113).NamedBank := by
  have cert := CompactRows.cover10_113
  exact Stencil.NamedBank.empty cert

theorem row842 : (packedStencil 10 842).NamedBank := by
  have cert := CompactRows.cover10_842
  exact SparsePlan.bank_fixed cert 193 (by decide +kernel) (by decide +kernel)

theorem row1571 : (packedStencil 10 1571).NamedBank := by
  have cert := CompactRows.cover10_1571
  exact SparsePlan.bank_fixed cert 13 (by decide +kernel) (by decide +kernel)

theorem row356 : (packedStencil 10 356).NamedBank := by
  have cert := CompactRows.cover10_356
  exact SparsePlan.bank_fixed cert 67 (by decide +kernel) (by decide +kernel)

theorem row1085 : (packedStencil 10 1085).NamedBank := by
  have cert := CompactRows.cover10_1085
  have equal : alpha1betaRevModes.m1085.bad = Sparsealpha1betaRevPlan16.bad1085 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan16.codes1085 Sparsealpha1betaRevPlan16.d1085
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan16.ok1085

theorem row599 : (packedStencil 10 599).NamedBank := by
  have cert := CompactRows.cover10_599
  let rare : List ℕ := [13,15,45,47]
  have select : ∀ z : Fin (2^(packedStencil 10 599).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 10 599).kinds z.val.testBit ∉ rare := by decide +kernel
  have ordinary : SparsePlan.regularWords (packedStencil 10 599).kinds rare alpha1betaRevModes.m599.bad =
      Sparsealpha1betaRevPlan4.bad599 := by decide +kernel
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which
    · apply alpha1betaRevClass599S13.extension
      rw [which]
      decide +kernel
    · apply alpha1betaRevClass599S13.extension
      rw [which]
      decide +kernel
    · apply alpha1betaRevClass599S13.extension
      rw [which]
      decide +kernel
    · apply alpha1betaRevClass599S13.extension
      rw [which]
      decide +kernel
  · exact ByClass.single (SparsePlan.regular_request Sparsealpha1betaRevPlan4.codes599 Sparsealpha1betaRevPlan4.d599
      (by decide +kernel) (by decide +kernel) ordinary Sparsealpha1betaRevPlan4.ok599 (select z difficult))

def codes : List ℕ := [1058,1787,572,1301,896,410,113,842,1571,356,1085,599]

theorem covered : ∀ w ∈ codes, (packedStencil 10 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1058
  · exact row1787
  · exact row572
  · exact row1301
  · exact row896
  · exact row410
  · exact row113
  · exact row842
  · exact row1571
  · exact row356
  · exact row1085
  · exact row599

end Seven.GateCore.alpha1betaRevCompactBank26
