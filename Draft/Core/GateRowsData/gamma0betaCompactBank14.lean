module

public import Draft.Core.GateSparseChart
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan0
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan2
public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Compact2Level0Part0
public import Draft.Core.GateRowsData.Compact2Level0Part1
public import Draft.Core.GateRowsData.Compact2Level1Part0
public import Draft.Core.GateRowsData.Compact2Level1Part1
public import Draft.Core.GateRowsData.Compact2Level1Part2
public import Draft.Core.GateRowsData.Compact2Level1Part3
public import Draft.Core.GateRowsData.Compact2Level1Part4
public import Draft.Core.GateSinglePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.gamma0betaCompactBank14

open GateBits GateTable

theorem row842 : (packedStencil 2 842).NamedBank := by
  have cert := CompactRows.cover2_842
  exact Stencil.NamedBank.empty cert

theorem row356 : (packedStencil 2 356).NamedBank := by
  have cert := CompactRows.cover2_356
  have equal : gamma0betaModes.m356.bad = Sparsegamma0betaPlan0.bad356 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan0.codes356 Sparsegamma0betaPlan0.d356
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan0.ok356

theorem row194 : (packedStencil 2 194).NamedBank := by
  have cert := CompactRows.cover2_194
  exact Stencil.NamedBank.empty cert

theorem row788 : (packedStencil 2 788).NamedBank := by
  have cert := CompactRows.cover2_788
  exact Stencil.NamedBank.empty cert

theorem row302 : (packedStencil 2 302).NamedBank := by
  have cert := CompactRows.cover2_302
  exact Stencil.NamedBank.empty cert

theorem row140 : (packedStencil 2 140).NamedBank := by
  have cert := CompactRows.cover2_140
  exact Stencil.NamedBank.empty cert

theorem row824 : (packedStencil 2 824).NamedBank := by
  have cert := CompactRows.cover2_824
  have equal : gamma0betaModes.m824.bad = Sparsegamma0betaPlan2.bad824 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan2.codes824 Sparsegamma0betaPlan2.d824
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan2.ok824

theorem row338 : (packedStencil 2 338).NamedBank := by
  have cert := CompactRows.cover2_338
  exact Stencil.NamedBank.empty cert

theorem row176 : (packedStencil 2 176).NamedBank := by
  have cert := CompactRows.cover2_176
  exact Stencil.NamedBank.empty cert

theorem row770 : (packedStencil 2 770).NamedBank := by
  have cert := CompactRows.cover2_770
  have equal : gamma0betaModes.m770.bad = Sparsegamma0betaPlan2.bad770 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan2.codes770 Sparsegamma0betaPlan2.d770
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan2.ok770

theorem row284 : (packedStencil 2 284).NamedBank := by
  have cert := CompactRows.cover2_284
  have equal : gamma0betaModes.m284.bad = Sparsegamma0betaPlan0.bad284 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan0.codes284 Sparsegamma0betaPlan0.d284
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan0.ok284

theorem row122 : (packedStencil 2 122).NamedBank := by
  have cert := CompactRows.cover2_122
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [842,356,194,788,302,140,824,338,176,770,284,122]

theorem covered : ∀ w ∈ codes, (packedStencil 2 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row842
  · exact row356
  · exact row194
  · exact row788
  · exact row302
  · exact row140
  · exact row824
  · exact row338
  · exact row176
  · exact row770
  · exact row284
  · exact row122

end Seven.GateCore.gamma0betaCompactBank14
