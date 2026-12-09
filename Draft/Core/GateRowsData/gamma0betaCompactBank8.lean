module

public import Draft.Core.GateSparseChart
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan1
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan2
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan3
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan5
public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Compact2Level0Part1
public import Draft.Core.GateRowsData.Compact2Level0Part2
public import Draft.Core.GateRowsData.Compact2Level0Part3
public import Draft.Core.GateRowsData.Compact2Level0Part4
public import Draft.Core.GateRowsData.Compact2Level0Part6
public import Draft.Core.GateRowsData.Compact2Level1Part2
public import Draft.Core.GateRowsData.Compact2Level1Part4
public import Draft.Core.GateRowsData.Compact2Level1Part5
public import Draft.Core.GateRowsData.Compact2Level1Part6
public import Draft.Core.GateRowsData.Compact2Level1Part8
public import Draft.Core.GateSinglePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.gamma0betaCompactBank8

open GateBits GateTable

theorem row1570 : (packedStencil 2 1570).NamedBank := by
  have cert := CompactRows.cover2_1570
  have equal : gamma0betaModes.m1570.bad = Sparsegamma0betaPlan5.bad1570 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan5.codes1570 Sparsegamma0betaPlan5.d1570
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan5.ok1570

theorem row355 : (packedStencil 2 355).NamedBank := by
  have cert := CompactRows.cover2_355
  exact Stencil.NamedBank.empty cert

theorem row1084 : (packedStencil 2 1084).NamedBank := by
  have cert := CompactRows.cover2_1084
  have equal : gamma0betaModes.m1084.bad = Sparsegamma0betaPlan3.bad1084 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan3.codes1084 Sparsegamma0betaPlan3.d1084
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan3.ok1084

theorem row598 : (packedStencil 2 598).NamedBank := by
  have cert := CompactRows.cover2_598
  exact Stencil.NamedBank.empty cert

theorem row922 : (packedStencil 2 922).NamedBank := by
  have cert := CompactRows.cover2_922
  exact Stencil.NamedBank.empty cert

theorem row436 : (packedStencil 2 436).NamedBank := by
  have cert := CompactRows.cover2_436
  exact Stencil.NamedBank.empty cert

theorem row868 : (packedStencil 2 868).NamedBank := by
  have cert := CompactRows.cover2_868
  exact Stencil.NamedBank.empty cert

theorem row382 : (packedStencil 2 382).NamedBank := by
  have cert := CompactRows.cover2_382
  have equal : gamma0betaModes.m382.bad = Sparsegamma0betaPlan1.bad382 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan1.codes382 Sparsegamma0betaPlan1.d382
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan1.ok382

theorem row220 : (packedStencil 2 220).NamedBank := by
  have cert := CompactRows.cover2_220
  exact Stencil.NamedBank.empty cert

theorem row823 : (packedStencil 2 823).NamedBank := by
  have cert := CompactRows.cover2_823
  have equal : gamma0betaModes.m823.bad = Sparsegamma0betaPlan2.bad823 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan2.codes823 Sparsegamma0betaPlan2.d823
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan2.ok823

theorem row1552 : (packedStencil 2 1552).NamedBank := by
  have cert := CompactRows.cover2_1552
  exact Stencil.NamedBank.empty cert

theorem row337 : (packedStencil 2 337).NamedBank := by
  have cert := CompactRows.cover2_337
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [1570,355,1084,598,922,436,868,382,220,823,1552,337]

theorem covered : ∀ w ∈ codes, (packedStencil 2 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1570
  · exact row355
  · exact row1084
  · exact row598
  · exact row922
  · exact row436
  · exact row868
  · exact row382
  · exact row220
  · exact row823
  · exact row1552
  · exact row337

end Seven.GateCore.gamma0betaCompactBank8
