module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.AlphaScalarReading0
public import Draft.Core.GateRowsData.AlphaScalarReading1
public import Draft.Core.GateRowsData.AlphaScalarReading2
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan15
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan24
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan43
public import Draft.Core.GateRowsData.alpha1betaClass1821S16
public import Draft.Core.GateRowsData.alpha1betaClass1821S48
public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.alpha1betaCompactBank1

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row450 : (packedStencil 1 450).NamedBank := by
  have cert := CompactRows.cover1_450
  exact Stencil.NamedBank.empty cert

theorem row1125 : (packedStencil 1 1125).NamedBank := by
  have cert := CompactRows.cover1_1125
  have equal : alpha1betaModes.m1125.bad = Sparsealpha1betaPlan24.bad1125 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan24.codes1125 Sparsealpha1betaPlan24.d1125
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan24.ok1125

theorem row1650 : (packedStencil 1 1650).NamedBank := by
  have cert := CompactRows.cover1_1650
  exact Stencil.NamedBank.empty cert

theorem row1164 : (packedStencil 1 1164).NamedBank := by
  have cert := CompactRows.cover1_1164
  exact Stencil.NamedBank.empty cert

theorem row678 : (packedStencil 1 678).NamedBank := by
  have cert := CompactRows.cover1_678
  exact Stencil.NamedBank.empty cert

theorem row948 : (packedStencil 1 948).NamedBank := by
  have cert := CompactRows.cover1_948
  exact Stencil.NamedBank.empty cert

theorem row462 : (packedStencil 1 462).NamedBank := by
  have cert := CompactRows.cover1_462
  exact Stencil.NamedBank.empty cert

theorem row1632 : (packedStencil 1 1632).NamedBank := by
  have cert := CompactRows.cover1_1632
  exact Stencil.NamedBank.empty cert

theorem row1146 : (packedStencil 1 1146).NamedBank := by
  have cert := CompactRows.cover1_1146
  exact SparsePlan.bank_fixed cert 135 (by decide +kernel) (by decide +kernel)

theorem row660 : (packedStencil 1 660).NamedBank := by
  have cert := CompactRows.cover1_660
  exact Stencil.NamedBank.empty cert

theorem row1092 : (packedStencil 1 1092).NamedBank := by
  have cert := CompactRows.cover1_1092
  have equal : alpha1betaModes.m1092.bad = Sparsealpha1betaPlan15.bad1092 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan15.codes1092 Sparsealpha1betaPlan15.d1092
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan15.ok1092

theorem row1821 : (packedStencil 1 1821).NamedBank := by
  have cert := CompactRows.cover1_1821
  let rare : List ℕ := [16,48,80,112]
  have select : ∀ z : Fin (2^(packedStencil 1 1821).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 1 1821).kinds z.val.testBit ∉ rare := by decide +kernel
  have ordinary : SparsePlan.regularWords (packedStencil 1 1821).kinds rare alpha1betaModes.m1821.bad =
      Sparsealpha1betaPlan43.bad1821 := by decide +kernel
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which
    · apply alpha1betaClass1821S16.extension
      rw [which]
      decide +kernel
    · apply alpha1betaClass1821S48.extension
      rw [which]
      decide +kernel
    · apply alpha1betaClass1821S16.extension
      rw [which]
      decide +kernel
    · apply alpha1betaClass1821S48.extension
      rw [which]
      decide +kernel
  · exact ByClass.single (SparsePlan.regular_request Sparsealpha1betaPlan43.codes1821 Sparsealpha1betaPlan43.d1821
      (by decide +kernel) (by decide +kernel) ordinary Sparsealpha1betaPlan43.ok1821 (select z difficult))

def codes : List ℕ := [450,1125,1650,1164,678,948,462,1632,1146,660,1092,1821]

theorem covered : ∀ w ∈ codes, (packedStencil 1 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row450
  · exact row1125
  · exact row1650
  · exact row1164
  · exact row678
  · exact row948
  · exact row462
  · exact row1632
  · exact row1146
  · exact row660
  · exact row1092
  · exact row1821

end Seven.GateCore.alpha1betaCompactBank1
