module

public import Draft.Core.GateSparseChart
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan1
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan3
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan4
public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Compact2Level0Part0
public import Draft.Core.GateRowsData.Compact2Level0Part2
public import Draft.Core.GateRowsData.Compact2Level0Part3
public import Draft.Core.GateRowsData.Compact2Level0Part4
public import Draft.Core.GateRowsData.Compact2Level0Part6
public import Draft.Core.GateRowsData.Compact2Level1Part1
public import Draft.Core.GateRowsData.Compact2Level1Part2
public import Draft.Core.GateRowsData.Compact2Level1Part3
public import Draft.Core.GateRowsData.Compact2Level1Part5
public import Draft.Core.GateRowsData.Compact2Level1Part6
public import Draft.Core.GateRowsData.Compact2Level1Part7
public import Draft.Core.GateSinglePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.gamma0betaCompactBank3

open GateBits GateTable

theorem row1074 : (packedStencil 2 1074).NamedBank := by
  have cert := CompactRows.cover2_1074
  exact Stencil.NamedBank.empty cert

theorem row588 : (packedStencil 2 588).NamedBank := by
  have cert := CompactRows.cover2_588
  exact Stencil.NamedBank.empty cert

theorem row912 : (packedStencil 2 912).NamedBank := by
  have cert := CompactRows.cover2_912
  exact Stencil.NamedBank.empty cert

theorem row426 : (packedStencil 2 426).NamedBank := by
  have cert := CompactRows.cover2_426
  exact Stencil.NamedBank.empty cert

theorem row858 : (packedStencil 2 858).NamedBank := by
  have cert := CompactRows.cover2_858
  have equal : gamma0betaModes.m858.bad = Sparsegamma0betaPlan3.bad858 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan3.codes858 Sparsegamma0betaPlan3.d858
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan3.ok858

theorem row372 : (packedStencil 2 372).NamedBank := by
  have cert := CompactRows.cover2_372
  have equal : gamma0betaModes.m372.bad = Sparsegamma0betaPlan1.bad372 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan1.codes372 Sparsegamma0betaPlan1.d372
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan1.ok372

theorem row210 : (packedStencil 2 210).NamedBank := by
  have cert := CompactRows.cover2_210
  exact Stencil.NamedBank.empty cert

theorem row804 : (packedStencil 2 804).NamedBank := by
  have cert := CompactRows.cover2_804
  exact Stencil.NamedBank.empty cert

theorem row318 : (packedStencil 2 318).NamedBank := by
  have cert := CompactRows.cover2_318
  exact Stencil.NamedBank.empty cert

theorem row156 : (packedStencil 2 156).NamedBank := by
  have cert := CompactRows.cover2_156
  exact Stencil.NamedBank.empty cert

theorem row1140 : (packedStencil 2 1140).NamedBank := by
  have cert := CompactRows.cover2_1140
  have equal : gamma0betaModes.m1140.bad = Sparsegamma0betaPlan4.bad1140 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan4.codes1140 Sparsegamma0betaPlan4.d1140
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan4.ok1140

theorem row924 : (packedStencil 2 924).NamedBank := by
  have cert := CompactRows.cover2_924
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [1074,588,912,426,858,372,210,804,318,156,1140,924]

theorem covered : ∀ w ∈ codes, (packedStencil 2 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1074
  · exact row588
  · exact row912
  · exact row426
  · exact row858
  · exact row372
  · exact row210
  · exact row804
  · exact row318
  · exact row156
  · exact row1140
  · exact row924

end Seven.GateCore.gamma0betaCompactBank3
