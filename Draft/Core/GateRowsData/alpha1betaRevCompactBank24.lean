module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan19
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan5
public import Draft.Core.GateRowsData.alpha1betaRevClass605S29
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

namespace Seven.GateCore.alpha1betaRevCompactBank24

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row623 : (packedStencil 10 623).NamedBank := by
  have cert := CompactRows.cover10_623
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

theorem row218 : (packedStencil 10 218).NamedBank := by
  have cert := CompactRows.cover10_218
  exact Stencil.NamedBank.empty cert

theorem row902 : (packedStencil 10 902).NamedBank := by
  have cert := CompactRows.cover10_902
  exact SparsePlan.bank_fixed cert 37 (by decide +kernel) (by decide +kernel)

theorem row416 : (packedStencil 10 416).NamedBank := by
  have cert := CompactRows.cover10_416
  exact Stencil.NamedBank.empty cert

theorem row119 : (packedStencil 10 119).NamedBank := by
  have cert := CompactRows.cover10_119
  exact Stencil.NamedBank.empty cert

theorem row848 : (packedStencil 10 848).NamedBank := by
  have cert := CompactRows.cover10_848
  exact SparsePlan.bank_fixed cert 67 (by decide +kernel) (by decide +kernel)

theorem row1577 : (packedStencil 10 1577).NamedBank := by
  have cert := CompactRows.cover10_1577
  exact SparsePlan.bank_fixed cert 13 (by decide +kernel) (by decide +kernel)

theorem row362 : (packedStencil 10 362).NamedBank := by
  have cert := CompactRows.cover10_362
  exact SparsePlan.bank_fixed cert 170 (by decide +kernel) (by decide +kernel)

theorem row1091 : (packedStencil 10 1091).NamedBank := by
  have cert := CompactRows.cover10_1091
  have equal : alpha1betaRevModes.m1091.bad = Sparsealpha1betaRevPlan19.bad1091 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan19.codes1091 Sparsealpha1betaRevPlan19.d1091
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan19.ok1091

theorem row605 : (packedStencil 10 605).NamedBank := by
  have cert := CompactRows.cover10_605
  let rare : List ℕ := [29,31,61,63]
  have select : ∀ z : Fin (2^(packedStencil 10 605).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 10 605).kinds z.val.testBit ∉ rare := by decide +kernel
  have ordinary : SparsePlan.regularWords (packedStencil 10 605).kinds rare alpha1betaRevModes.m605.bad =
      Sparsealpha1betaRevPlan5.bad605 := by decide +kernel
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which
    · apply alpha1betaRevClass605S29.extension
      rw [which]
      decide +kernel
    · apply alpha1betaRevClass605S29.extension
      rw [which]
      decide +kernel
    · apply alpha1betaRevClass605S29.extension
      rw [which]
      decide +kernel
    · apply alpha1betaRevClass605S29.extension
      rw [which]
      decide +kernel
  · exact ByClass.single (SparsePlan.regular_request Sparsealpha1betaRevPlan5.codes605 Sparsealpha1betaRevPlan5.d605
      (by decide +kernel) (by decide +kernel) ordinary Sparsealpha1betaRevPlan5.ok605 (select z difficult))

theorem row200 : (packedStencil 10 200).NamedBank := by
  have cert := CompactRows.cover10_200
  exact Stencil.NamedBank.empty cert

theorem row65 : (packedStencil 10 65).NamedBank := by
  have cert := CompactRows.cover10_65
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [623,218,902,416,119,848,1577,362,1091,605,200,65]

theorem covered : ∀ w ∈ codes, (packedStencil 10 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row623
  · exact row218
  · exact row902
  · exact row416
  · exact row119
  · exact row848
  · exact row1577
  · exact row362
  · exact row1091
  · exact row605
  · exact row200
  · exact row65

end Seven.GateCore.alpha1betaRevCompactBank24
