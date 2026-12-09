module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan20
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan42
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan5
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan50
public import Draft.Core.GateRowsData.alpha1betaRevClass1821S15
public import Draft.Core.GateRowsData.alpha1betaRevClass1821S47
public import Draft.Core.GateRowsData.alpha1betaRevModes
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

namespace Seven.GateCore.alpha1betaRevCompactBank3

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row462 : (packedStencil 10 462).NamedBank := by
  have cert := CompactRows.cover10_462
  exact Stencil.NamedBank.empty cert

theorem row903 : (packedStencil 10 903).NamedBank := by
  have cert := CompactRows.cover10_903
  exact Stencil.NamedBank.empty cert

theorem row1632 : (packedStencil 10 1632).NamedBank := by
  have cert := CompactRows.cover10_1632
  exact Stencil.NamedBank.empty cert

theorem row417 : (packedStencil 10 417).NamedBank := by
  have cert := CompactRows.cover10_417
  exact Stencil.NamedBank.empty cert

theorem row1146 : (packedStencil 10 1146).NamedBank := by
  have cert := CompactRows.cover10_1146
  exact SparsePlan.bank_fixed cert 135 (by decide +kernel) (by decide +kernel)

theorem row660 : (packedStencil 10 660).NamedBank := by
  have cert := CompactRows.cover10_660
  exact Stencil.NamedBank.empty cert

theorem row849 : (packedStencil 10 849).NamedBank := by
  have cert := CompactRows.cover10_849
  exact SparsePlan.bank_fixed cert 11 (by decide +kernel) (by decide +kernel)

theorem row1578 : (packedStencil 10 1578).NamedBank := by
  have cert := CompactRows.cover10_1578
  have equal : alpha1betaRevModes.m1578.bad = Sparsealpha1betaRevPlan42.bad1578 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan42.codes1578 Sparsealpha1betaRevPlan42.d1578
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan42.ok1578

theorem row363 : (packedStencil 10 363).NamedBank := by
  have cert := CompactRows.cover10_363
  exact SparsePlan.bank_fixed cert 161 (by decide +kernel) (by decide +kernel)

theorem row1092 : (packedStencil 10 1092).NamedBank := by
  have cert := CompactRows.cover10_1092
  have equal : alpha1betaRevModes.m1092.bad = Sparsealpha1betaRevPlan20.bad1092 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan20.codes1092 Sparsealpha1betaRevPlan20.d1092
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan20.ok1092

theorem row1821 : (packedStencil 10 1821).NamedBank := by
  have cert := CompactRows.cover10_1821
  let rare : List ℕ := [15,47,79,111]
  have select : ∀ z : Fin (2^(packedStencil 10 1821).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 10 1821).kinds z.val.testBit ∉ rare := by decide +kernel
  have ordinary : SparsePlan.regularWords (packedStencil 10 1821).kinds rare alpha1betaRevModes.m1821.bad =
      Sparsealpha1betaRevPlan50.bad1821 := by decide +kernel
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which
    · apply alpha1betaRevClass1821S15.extension
      rw [which]
      decide +kernel
    · apply alpha1betaRevClass1821S47.extension
      rw [which]
      decide +kernel
    · apply alpha1betaRevClass1821S15.extension
      rw [which]
      decide +kernel
    · apply alpha1betaRevClass1821S47.extension
      rw [which]
      decide +kernel
  · exact ByClass.single (SparsePlan.regular_request Sparsealpha1betaRevPlan50.codes1821 Sparsealpha1betaRevPlan50.d1821
      (by decide +kernel) (by decide +kernel) ordinary Sparsealpha1betaRevPlan50.ok1821 (select z difficult))

theorem row606 : (packedStencil 10 606).NamedBank := by
  have cert := CompactRows.cover10_606
  have equal : alpha1betaRevModes.m606.bad = Sparsealpha1betaRevPlan5.bad606 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan5.codes606 Sparsealpha1betaRevPlan5.d606
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan5.ok606

def codes : List ℕ := [462,903,1632,417,1146,660,849,1578,363,1092,1821,606]

theorem covered : ∀ w ∈ codes, (packedStencil 10 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row462
  · exact row903
  · exact row1632
  · exact row417
  · exact row1146
  · exact row660
  · exact row849
  · exact row1578
  · exact row363
  · exact row1092
  · exact row1821
  · exact row606

end Seven.GateCore.alpha1betaRevCompactBank3
