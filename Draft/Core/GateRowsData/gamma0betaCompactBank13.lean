module

public import Draft.Core.GateSparseChart
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan2
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan3
public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Compact2Level0Part0
public import Draft.Core.GateRowsData.Compact2Level0Part1
public import Draft.Core.GateRowsData.Compact2Level0Part2
public import Draft.Core.GateRowsData.Compact2Level0Part4
public import Draft.Core.GateRowsData.Compact2Level0Part5
public import Draft.Core.GateRowsData.Compact2Level1Part1
public import Draft.Core.GateRowsData.Compact2Level1Part2
public import Draft.Core.GateRowsData.Compact2Level1Part3
public import Draft.Core.GateRowsData.Compact2Level1Part4
public import Draft.Core.GateRowsData.Compact2Level1Part5
public import Draft.Core.GateRowsData.Compact2Level1Part7
public import Draft.Core.GateSinglePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.gamma0betaCompactBank13

open GateBits GateTable

theorem row848 : (packedStencil 2 848).NamedBank := by
  have cert := CompactRows.cover2_848
  have equal : gamma0betaModes.m848.bad = Sparsegamma0betaPlan2.bad848 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan2.codes848 Sparsegamma0betaPlan2.d848
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan2.ok848

theorem row362 : (packedStencil 2 362).NamedBank := by
  have cert := CompactRows.cover2_362
  exact Stencil.NamedBank.empty cert

theorem row200 : (packedStencil 2 200).NamedBank := by
  have cert := CompactRows.cover2_200
  exact Stencil.NamedBank.empty cert

theorem row794 : (packedStencil 2 794).NamedBank := by
  have cert := CompactRows.cover2_794
  exact Stencil.NamedBank.empty cert

theorem row308 : (packedStencil 2 308).NamedBank := by
  have cert := CompactRows.cover2_308
  exact Stencil.NamedBank.empty cert

theorem row146 : (packedStencil 2 146).NamedBank := by
  have cert := CompactRows.cover2_146
  exact Stencil.NamedBank.empty cert

theorem row128 : (packedStencil 2 128).NamedBank := by
  have cert := CompactRows.cover2_128
  exact Stencil.NamedBank.empty cert

theorem row1544 : (packedStencil 2 1544).NamedBank := by
  have cert := CompactRows.cover2_1544
  exact Stencil.NamedBank.empty cert

theorem row1058 : (packedStencil 2 1058).NamedBank := by
  have cert := CompactRows.cover2_1058
  have equal : gamma0betaModes.m1058.bad = Sparsegamma0betaPlan3.bad1058 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan3.codes1058 Sparsegamma0betaPlan3.d1058
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan3.ok1058

theorem row572 : (packedStencil 2 572).NamedBank := by
  have cert := CompactRows.cover2_572
  exact Stencil.NamedBank.empty cert

theorem row896 : (packedStencil 2 896).NamedBank := by
  have cert := CompactRows.cover2_896
  exact Stencil.NamedBank.empty cert

theorem row410 : (packedStencil 2 410).NamedBank := by
  have cert := CompactRows.cover2_410
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [848,362,200,794,308,146,128,1544,1058,572,896,410]

theorem covered : ∀ w ∈ codes, (packedStencil 2 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row848
  · exact row362
  · exact row200
  · exact row794
  · exact row308
  · exact row146
  · exact row128
  · exact row1544
  · exact row1058
  · exact row572
  · exact row896
  · exact row410

end Seven.GateCore.gamma0betaCompactBank13
