module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan2
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan4
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan8
public import Draft.Core.GateRowsData.alpha1betaRevClass583S11
public import Draft.Core.GateRowsData.alpha1betaRevModes
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read0
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read1
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read2
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel2Read0
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel3Read0
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.alpha1betaRevCompactBank21

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row583 : (packedStencil 10 583).NamedBank := by
  have cert := CompactRows.cover10_583
  let rare : List ℕ := [11,15,43,47]
  have select : ∀ z : Fin (2^(packedStencil 10 583).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 10 583).kinds z.val.testBit ∉ rare := by decide +kernel
  have ordinary : SparsePlan.regularWords (packedStencil 10 583).kinds rare alpha1betaRevModes.m583.bad =
      Sparsealpha1betaRevPlan4.bad583 := by decide +kernel
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which
    · apply alpha1betaRevClass583S11.extension
      rw [which]
      decide +kernel
    · apply alpha1betaRevClass583S11.extension
      rw [which]
      decide +kernel
    · apply alpha1betaRevClass583S11.extension
      rw [which]
      decide +kernel
    · apply alpha1betaRevClass583S11.extension
      rw [which]
      decide +kernel
  · exact ByClass.single (SparsePlan.regular_request Sparsealpha1betaRevPlan4.codes583 Sparsealpha1betaRevPlan4.d583
      (by decide +kernel) (by decide +kernel) ordinary Sparsealpha1betaRevPlan4.ok583 (select z difficult))

theorem row178 : (packedStencil 10 178).NamedBank := by
  have cert := CompactRows.cover10_178
  exact Stencil.NamedBank.empty cert

theorem row43 : (packedStencil 10 43).NamedBank := by
  have cert := CompactRows.cover10_43
  exact Stencil.NamedBank.empty cert

theorem row772 : (packedStencil 10 772).NamedBank := by
  have cert := CompactRows.cover10_772
  exact Stencil.NamedBank.empty cert

theorem row286 : (packedStencil 10 286).NamedBank := by
  have cert := CompactRows.cover10_286
  exact Stencil.NamedBank.empty cert

theorem row124 : (packedStencil 10 124).NamedBank := by
  have cert := CompactRows.cover10_124
  exact Stencil.NamedBank.empty cert

theorem row853 : (packedStencil 10 853).NamedBank := by
  have cert := CompactRows.cover10_853
  have equal : alpha1betaRevModes.m853.bad = Sparsealpha1betaRevPlan8.bad853 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan8.codes853 Sparsealpha1betaRevPlan8.d853
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan8.ok853

theorem row367 : (packedStencil 10 367).NamedBank := by
  have cert := CompactRows.cover10_367
  have equal : alpha1betaRevModes.m367.bad = Sparsealpha1betaRevPlan2.bad367 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan2.codes367 Sparsealpha1betaRevPlan2.d367
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan2.ok367

theorem row70 : (packedStencil 10 70).NamedBank := by
  have cert := CompactRows.cover10_70
  exact Stencil.NamedBank.empty cert

theorem row151 : (packedStencil 10 151).NamedBank := by
  have cert := CompactRows.cover10_151
  exact SparsePlan.bank_fixed cert 71 (by decide +kernel) (by decide +kernel)

theorem row25 : (packedStencil 10 25).NamedBank := by
  have cert := CompactRows.cover10_25
  exact Stencil.NamedBank.empty cert

theorem row754 : (packedStencil 10 754).NamedBank := by
  have cert := CompactRows.cover10_754
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [583,178,43,772,286,124,853,367,70,151,25,754]

theorem covered : ∀ w ∈ codes, (packedStencil 10 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row583
  · exact row178
  · exact row43
  · exact row772
  · exact row286
  · exact row124
  · exact row853
  · exact row367
  · exact row70
  · exact row151
  · exact row25
  · exact row754

end Seven.GateCore.alpha1betaRevCompactBank21
