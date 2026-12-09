module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.AlphaScalarReading0
public import Draft.Core.GateRowsData.AlphaScalarReading1
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan14
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan20
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan3
public import Draft.Core.GateRowsData.alpha1betaClass605S0
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateRowsData.alpha1betaTransportLevel1Read0
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.alpha1betaCompactBank13

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row920 : (packedStencil 1 920).NamedBank := by
  have cert := CompactRows.cover1_920
  exact Stencil.NamedBank.empty cert

theorem row434 : (packedStencil 1 434).NamedBank := by
  have cert := CompactRows.cover1_434
  exact Stencil.NamedBank.empty cert

theorem row1109 : (packedStencil 1 1109).NamedBank := by
  have cert := CompactRows.cover1_1109
  have equal : alpha1betaModes.m1109.bad = Sparsealpha1betaPlan20.bad1109 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan20.codes1109 Sparsealpha1betaPlan20.d1109
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan20.ok1109

theorem row902 : (packedStencil 1 902).NamedBank := by
  have cert := CompactRows.cover1_902
  exact SparsePlan.bank_fixed cert 193 (by decide +kernel) (by decide +kernel)

theorem row416 : (packedStencil 1 416).NamedBank := by
  have cert := CompactRows.cover1_416
  exact Stencil.NamedBank.empty cert

theorem row1577 : (packedStencil 1 1577).NamedBank := by
  have cert := CompactRows.cover1_1577
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

theorem row1091 : (packedStencil 1 1091).NamedBank := by
  have cert := CompactRows.cover1_1091
  have equal : alpha1betaModes.m1091.bad = Sparsealpha1betaPlan14.bad1091 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan14.codes1091 Sparsealpha1betaPlan14.d1091
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan14.ok1091

theorem row605 : (packedStencil 1 605).NamedBank := by
  have cert := CompactRows.cover1_605
  let rare : List ℕ := [0,2,32,34]
  have select : ∀ z : Fin (2^(packedStencil 1 605).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 1 605).kinds z.val.testBit ∉ rare := by decide +kernel
  have ordinary : SparsePlan.regularWords (packedStencil 1 605).kinds rare alpha1betaModes.m605.bad =
      Sparsealpha1betaPlan3.bad605 := by decide +kernel
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which
    · apply alpha1betaClass605S0.extension
      rw [which]
      decide +kernel
    · apply alpha1betaClass605S0.extension
      rw [which]
      decide +kernel
    · apply alpha1betaClass605S0.extension
      rw [which]
      decide +kernel
    · apply alpha1betaClass605S0.extension
      rw [which]
      decide +kernel
  · exact ByClass.single (SparsePlan.regular_request Sparsealpha1betaPlan3.codes605 Sparsealpha1betaPlan3.d605
      (by decide +kernel) (by decide +kernel) ordinary Sparsealpha1betaPlan3.ok605 (select z difficult))

theorem row200 : (packedStencil 1 200).NamedBank := by
  have cert := CompactRows.cover1_200
  exact Stencil.NamedBank.empty cert

theorem row794 : (packedStencil 1 794).NamedBank := by
  have cert := CompactRows.cover1_794
  exact Stencil.NamedBank.empty cert

theorem row308 : (packedStencil 1 308).NamedBank := by
  have cert := CompactRows.cover1_308
  exact Stencil.NamedBank.empty cert

theorem row875 : (packedStencil 1 875).NamedBank := by
  have cert := CompactRows.cover1_875
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

def codes : List ℕ := [920,434,1109,902,416,1577,1091,605,200,794,308,875]

theorem covered : ∀ w ∈ codes, (packedStencil 1 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row920
  · exact row434
  · exact row1109
  · exact row902
  · exact row416
  · exact row1577
  · exact row1091
  · exact row605
  · exact row200
  · exact row794
  · exact row308
  · exact row875

end Seven.GateCore.alpha1betaCompactBank13
