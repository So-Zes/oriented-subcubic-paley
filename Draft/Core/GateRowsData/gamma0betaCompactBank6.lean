module

public import Draft.Core.GateSparseChart
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan1
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan3
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan4
public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Compact2Level0Part1
public import Draft.Core.GateRowsData.Compact2Level0Part2
public import Draft.Core.GateRowsData.Compact2Level0Part3
public import Draft.Core.GateRowsData.Compact2Level0Part4
public import Draft.Core.GateRowsData.Compact2Level0Part5
public import Draft.Core.GateRowsData.Compact2Level0Part6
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

namespace Seven.GateCore.gamma0betaCompactBank6

open GateBits GateTable

theorem row1144 : (packedStencil 2 1144).NamedBank := by
  have cert := CompactRows.cover2_1144
  have equal : gamma0betaModes.m1144.bad = Sparsegamma0betaPlan4.bad1144 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan4.codes1144 Sparsegamma0betaPlan4.d1144
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan4.ok1144

theorem row658 : (packedStencil 2 658).NamedBank := by
  have cert := CompactRows.cover2_658
  have equal : gamma0betaModes.m658.bad = Sparsegamma0betaPlan1.bad658 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan1.codes658 Sparsegamma0betaPlan1.d658
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan1.ok658

theorem row847 : (packedStencil 2 847).NamedBank := by
  have cert := CompactRows.cover2_847
  exact Stencil.NamedBank.empty cert

theorem row1576 : (packedStencil 2 1576).NamedBank := by
  have cert := CompactRows.cover2_1576
  exact Stencil.NamedBank.empty cert

theorem row361 : (packedStencil 2 361).NamedBank := by
  have cert := CompactRows.cover2_361
  exact Stencil.NamedBank.empty cert

theorem row1090 : (packedStencil 2 1090).NamedBank := by
  have cert := CompactRows.cover2_1090
  have equal : gamma0betaModes.m1090.bad = Sparsegamma0betaPlan4.bad1090 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan4.codes1090 Sparsegamma0betaPlan4.d1090
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan4.ok1090

theorem row604 : (packedStencil 2 604).NamedBank := by
  have cert := CompactRows.cover2_604
  have equal : gamma0betaModes.m604.bad = Sparsegamma0betaPlan1.bad604 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan1.codes604 Sparsegamma0betaPlan1.d604
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan1.ok604

theorem row928 : (packedStencil 2 928).NamedBank := by
  have cert := CompactRows.cover2_928
  exact Stencil.NamedBank.empty cert

theorem row442 : (packedStencil 2 442).NamedBank := by
  have cert := CompactRows.cover2_442
  exact Stencil.NamedBank.empty cert

theorem row874 : (packedStencil 2 874).NamedBank := by
  have cert := CompactRows.cover2_874
  have equal : gamma0betaModes.m874.bad = Sparsegamma0betaPlan3.bad874 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan3.codes874 Sparsegamma0betaPlan3.d874
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan3.ok874

theorem row388 : (packedStencil 2 388).NamedBank := by
  have cert := CompactRows.cover2_388
  exact Stencil.NamedBank.empty cert

theorem row226 : (packedStencil 2 226).NamedBank := by
  have cert := CompactRows.cover2_226
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [1144,658,847,1576,361,1090,604,928,442,874,388,226]

theorem covered : ∀ w ∈ codes, (packedStencil 2 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1144
  · exact row658
  · exact row847
  · exact row1576
  · exact row361
  · exact row1090
  · exact row604
  · exact row928
  · exact row442
  · exact row874
  · exact row388
  · exact row226

end Seven.GateCore.gamma0betaCompactBank6
