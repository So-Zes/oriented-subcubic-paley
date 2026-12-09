module

public import Draft.Core.GateSparseChart
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan1
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan4
public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Compact2Level0Part1
public import Draft.Core.GateRowsData.Compact2Level0Part2
public import Draft.Core.GateRowsData.Compact2Level0Part3
public import Draft.Core.GateRowsData.Compact2Level0Part4
public import Draft.Core.GateRowsData.Compact2Level0Part5
public import Draft.Core.GateRowsData.Compact2Level1Part2
public import Draft.Core.GateRowsData.Compact2Level1Part4
public import Draft.Core.GateRowsData.Compact2Level1Part5
public import Draft.Core.GateRowsData.Compact2Level1Part6
public import Draft.Core.GateRowsData.Compact2Level1Part7
public import Draft.Core.GateRowsData.Compact2Level1Part8
public import Draft.Core.GateSinglePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.gamma0betaCompactBank2

open GateBits GateTable

theorem row660 : (packedStencil 2 660).NamedBank := by
  have cert := CompactRows.cover2_660
  exact Stencil.NamedBank.empty cert

theorem row849 : (packedStencil 2 849).NamedBank := by
  have cert := CompactRows.cover2_849
  exact Stencil.NamedBank.empty cert

theorem row1578 : (packedStencil 2 1578).NamedBank := by
  have cert := CompactRows.cover2_1578
  exact Stencil.NamedBank.empty cert

theorem row363 : (packedStencil 2 363).NamedBank := by
  have cert := CompactRows.cover2_363
  have equal : gamma0betaModes.m363.bad = Sparsegamma0betaPlan1.bad363 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan1.codes363 Sparsegamma0betaPlan1.d363
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan1.ok363

theorem row1092 : (packedStencil 2 1092).NamedBank := by
  have cert := CompactRows.cover2_1092
  have equal : gamma0betaModes.m1092.bad = Sparsegamma0betaPlan4.bad1092 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan4.codes1092 Sparsegamma0betaPlan4.d1092
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan4.ok1092

theorem row606 : (packedStencil 2 606).NamedBank := by
  have cert := CompactRows.cover2_606
  exact Stencil.NamedBank.empty cert

theorem row930 : (packedStencil 2 930).NamedBank := by
  have cert := CompactRows.cover2_930
  exact Stencil.NamedBank.empty cert

theorem row444 : (packedStencil 2 444).NamedBank := by
  have cert := CompactRows.cover2_444
  exact Stencil.NamedBank.empty cert

theorem row876 : (packedStencil 2 876).NamedBank := by
  have cert := CompactRows.cover2_876
  exact Stencil.NamedBank.empty cert

theorem row390 : (packedStencil 2 390).NamedBank := by
  have cert := CompactRows.cover2_390
  have equal : gamma0betaModes.m390.bad = Sparsegamma0betaPlan1.bad390 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan1.codes390 Sparsegamma0betaPlan1.d390
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan1.ok390

theorem row228 : (packedStencil 2 228).NamedBank := by
  have cert := CompactRows.cover2_228
  exact Stencil.NamedBank.empty cert

theorem row1560 : (packedStencil 2 1560).NamedBank := by
  have cert := CompactRows.cover2_1560
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [660,849,1578,363,1092,606,930,444,876,390,228,1560]

theorem covered : ∀ w ∈ codes, (packedStencil 2 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row660
  · exact row849
  · exact row1578
  · exact row363
  · exact row1092
  · exact row606
  · exact row930
  · exact row444
  · exact row876
  · exact row390
  · exact row228
  · exact row1560

end Seven.GateCore.gamma0betaCompactBank2
