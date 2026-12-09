module

public import Draft.Core.GateSparseChart
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan4
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan5
public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Compact2Level0Part0
public import Draft.Core.GateRowsData.Compact2Level0Part3
public import Draft.Core.GateRowsData.Compact2Level0Part4
public import Draft.Core.GateRowsData.Compact2Level0Part5
public import Draft.Core.GateRowsData.Compact2Level0Part6
public import Draft.Core.GateRowsData.Compact2Level1Part1
public import Draft.Core.GateRowsData.Compact2Level1Part3
public import Draft.Core.GateRowsData.Compact2Level1Part6
public import Draft.Core.GateRowsData.Compact2Level1Part7
public import Draft.Core.GateRowsData.Compact2Level1Part8
public import Draft.Core.GateRowsData.Compact2Level1Part9
public import Draft.Core.GateSinglePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.gamma0betaCompactBank5

open GateBits GateTable

theorem row780 : (packedStencil 2 780).NamedBank := by
  have cert := CompactRows.cover2_780
  exact Stencil.NamedBank.empty cert

theorem row294 : (packedStencil 2 294).NamedBank := by
  have cert := CompactRows.cover2_294
  exact Stencil.NamedBank.empty cert

theorem row132 : (packedStencil 2 132).NamedBank := by
  have cert := CompactRows.cover2_132
  exact Stencil.NamedBank.empty cert

theorem row1648 : (packedStencil 2 1648).NamedBank := by
  have cert := CompactRows.cover2_1648
  exact Stencil.NamedBank.empty cert

theorem row1162 : (packedStencil 2 1162).NamedBank := by
  have cert := CompactRows.cover2_1162
  have equal : gamma0betaModes.m1162.bad = Sparsegamma0betaPlan5.bad1162 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan5.codes1162 Sparsegamma0betaPlan5.d1162
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan5.ok1162

theorem row676 : (packedStencil 2 676).NamedBank := by
  have cert := CompactRows.cover2_676
  exact Stencil.NamedBank.empty cert

theorem row1594 : (packedStencil 2 1594).NamedBank := by
  have cert := CompactRows.cover2_1594
  exact Stencil.NamedBank.empty cert

theorem row1108 : (packedStencil 2 1108).NamedBank := by
  have cert := CompactRows.cover2_1108
  have equal : gamma0betaModes.m1108.bad = Sparsegamma0betaPlan4.bad1108 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan4.codes1108 Sparsegamma0betaPlan4.d1108
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan4.ok1108

theorem row622 : (packedStencil 2 622).NamedBank := by
  have cert := CompactRows.cover2_622
  exact Stencil.NamedBank.empty cert

theorem row946 : (packedStencil 2 946).NamedBank := by
  have cert := CompactRows.cover2_946
  exact Stencil.NamedBank.empty cert

theorem row460 : (packedStencil 2 460).NamedBank := by
  have cert := CompactRows.cover2_460
  exact Stencil.NamedBank.empty cert

theorem row1630 : (packedStencil 2 1630).NamedBank := by
  have cert := CompactRows.cover2_1630
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [780,294,132,1648,1162,676,1594,1108,622,946,460,1630]

theorem covered : ∀ w ∈ codes, (packedStencil 2 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row780
  · exact row294
  · exact row132
  · exact row1648
  · exact row1162
  · exact row676
  · exact row1594
  · exact row1108
  · exact row622
  · exact row946
  · exact row460
  · exact row1630

end Seven.GateCore.gamma0betaCompactBank5
