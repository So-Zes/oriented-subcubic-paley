module

public import Draft.Core.GateSparseChart
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan3
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan5
public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Compact2Level0Part2
public import Draft.Core.GateRowsData.Compact2Level0Part3
public import Draft.Core.GateRowsData.Compact2Level0Part4
public import Draft.Core.GateRowsData.Compact2Level0Part5
public import Draft.Core.GateRowsData.Compact2Level0Part6
public import Draft.Core.GateRowsData.Compact2Level1Part5
public import Draft.Core.GateRowsData.Compact2Level1Part6
public import Draft.Core.GateRowsData.Compact2Level1Part7
public import Draft.Core.GateRowsData.Compact2Level1Part9
public import Draft.Core.GateSinglePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.gamma0betaCompactBank1

open GateBits GateTable

theorem row612 : (packedStencil 2 612).NamedBank := by
  have cert := CompactRows.cover2_612
  exact Stencil.NamedBank.empty cert

theorem row936 : (packedStencil 2 936).NamedBank := by
  have cert := CompactRows.cover2_936
  exact Stencil.NamedBank.empty cert

theorem row450 : (packedStencil 2 450).NamedBank := by
  have cert := CompactRows.cover2_450
  exact Stencil.NamedBank.empty cert

theorem row882 : (packedStencil 2 882).NamedBank := by
  have cert := CompactRows.cover2_882
  exact Stencil.NamedBank.empty cert

theorem row396 : (packedStencil 2 396).NamedBank := by
  have cert := CompactRows.cover2_396
  exact Stencil.NamedBank.empty cert

theorem row1650 : (packedStencil 2 1650).NamedBank := by
  have cert := CompactRows.cover2_1650
  have equal : gamma0betaModes.m1650.bad = Sparsegamma0betaPlan5.bad1650 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan5.codes1650 Sparsegamma0betaPlan5.d1650
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan5.ok1650

theorem row1164 : (packedStencil 2 1164).NamedBank := by
  have cert := CompactRows.cover2_1164
  have equal : gamma0betaModes.m1164.bad = Sparsegamma0betaPlan5.bad1164 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan5.codes1164 Sparsegamma0betaPlan5.d1164
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan5.ok1164

theorem row678 : (packedStencil 2 678).NamedBank := by
  have cert := CompactRows.cover2_678
  exact Stencil.NamedBank.empty cert

theorem row948 : (packedStencil 2 948).NamedBank := by
  have cert := CompactRows.cover2_948
  have equal : gamma0betaModes.m948.bad = Sparsegamma0betaPlan3.bad948 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan3.codes948 Sparsegamma0betaPlan3.d948
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan3.ok948

theorem row462 : (packedStencil 2 462).NamedBank := by
  have cert := CompactRows.cover2_462
  exact Stencil.NamedBank.empty cert

theorem row1632 : (packedStencil 2 1632).NamedBank := by
  have cert := CompactRows.cover2_1632
  exact Stencil.NamedBank.empty cert

theorem row1146 : (packedStencil 2 1146).NamedBank := by
  have cert := CompactRows.cover2_1146
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [612,936,450,882,396,1650,1164,678,948,462,1632,1146]

theorem covered : ∀ w ∈ codes, (packedStencil 2 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row612
  · exact row936
  · exact row450
  · exact row882
  · exact row396
  · exact row1650
  · exact row1164
  · exact row678
  · exact row948
  · exact row462
  · exact row1632
  · exact row1146

end Seven.GateCore.gamma0betaCompactBank1
