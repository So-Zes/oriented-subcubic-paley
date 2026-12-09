module

public import Draft.Core.GateRowsData.PublishedTetraForks
public import Draft.Core.GateSparsePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan0
public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Compact2Level0Part0
public import Draft.Core.GateRowsData.Compact2Level0Part1
public import Draft.Core.GateRowsData.Compact2Level1Part0
public import Draft.Core.GateRowsData.Compact2Level1Part1
public import Draft.Core.GateRowsData.Compact2Level1Part2
public import Draft.Core.GateRowsData.Compact2Level1Part3
public import Draft.Core.GateRowsData.Compact2Level1Part4
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan2
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.gamma0betaCompactBank11

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row358 : (packedStencil 2 358).NamedBank := by
  have cert := CompactRows.cover2_358
  exact Stencil.NamedBank.empty cert

theorem row196 : (packedStencil 2 196).NamedBank := by
  have cert := CompactRows.cover2_196
  exact Stencil.NamedBank.empty cert

theorem row142 : (packedStencil 2 142).NamedBank := by
  have cert := CompactRows.cover2_142
  exact Stencil.NamedBank.empty cert

theorem row826 : (packedStencil 2 826).NamedBank := by
  have cert := CompactRows.cover2_826
  have equal : gamma0betaModes.m826.bad = Sparsegamma0betaPlan2.bad826 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan2.codes826 Sparsegamma0betaPlan2.d826
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan2.ok826

theorem row340 : (packedStencil 2 340).NamedBank := by
  have cert := CompactRows.cover2_340
  have equal : gamma0betaModes.m340.bad = Sparsegamma0betaPlan0.bad340 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan0.codes340 Sparsegamma0betaPlan0.d340
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan0.ok340

theorem row178 : (packedStencil 2 178).NamedBank := by
  have cert := CompactRows.cover2_178
  exact Stencil.NamedBank.empty cert

theorem row772 : (packedStencil 2 772).NamedBank := by
  have cert := CompactRows.cover2_772
  have equal : gamma0betaModes.m772.bad = Sparsegamma0betaPlan2.bad772 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan2.codes772 Sparsegamma0betaPlan2.d772
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan2.ok772

theorem row286 : (packedStencil 2 286).NamedBank := by
  have cert := CompactRows.cover2_286
  have equal : gamma0betaModes.m286.bad = Sparsegamma0betaPlan0.bad286 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan0.codes286 Sparsegamma0betaPlan0.d286
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan0.ok286

theorem row124 : (packedStencil 2 124).NamedBank :=
  PublishedTetraForks.gamma

theorem row70 : (packedStencil 2 70).NamedBank := by
  have cert := CompactRows.cover2_70
  exact Stencil.NamedBank.empty cert

theorem row754 : (packedStencil 2 754).NamedBank := by
  have cert := CompactRows.cover2_754
  exact Stencil.NamedBank.empty cert

theorem row268 : (packedStencil 2 268).NamedBank := by
  have cert := CompactRows.cover2_268
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [358,196,142,826,340,178,772,286,124,70,754,268]

theorem covered : ∀ w ∈ codes, (packedStencil 2 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row358
  · exact row196
  · exact row142
  · exact row826
  · exact row340
  · exact row178
  · exact row772
  · exact row286
  · exact row124
  · exact row70
  · exact row754
  · exact row268

end Seven.GateCore.gamma0betaCompactBank11
