module

public import Draft.Core.GateRowsData.K4GammaFork
public import Draft.Core.GateSparseChart
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan1
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan3
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan4
public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Compact2Level0Part2
public import Draft.Core.GateRowsData.Compact2Level0Part3
public import Draft.Core.GateRowsData.Compact2Level0Part4
public import Draft.Core.GateRowsData.Compact2Level0Part5
public import Draft.Core.GateRowsData.Compact2Level0Part6
public import Draft.Core.GateRowsData.Compact2Level1Part0
public import Draft.Core.GateRowsData.Compact2Level1Part5
public import Draft.Core.GateRowsData.Compact2Level1Part6
public import Draft.Core.GateRowsData.Compact2Level1Part8
public import Draft.Core.GateSinglePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.gamma0betaCompactBank12

open GateBits GateTable

theorem row106 : (packedStencil 2 106).NamedBank := K4GammaFork.gamma

theorem row52 : (packedStencil 2 52).NamedBank := by
  have cert := CompactRows.cover2_52
  exact Stencil.NamedBank.empty cert

theorem row1136 : (packedStencil 2 1136).NamedBank := by
  have cert := CompactRows.cover2_1136
  have equal : gamma0betaModes.m1136.bad = Sparsegamma0betaPlan4.bad1136 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan4.codes1136 Sparsegamma0betaPlan4.d1136
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan4.ok1136

theorem row1568 : (packedStencil 2 1568).NamedBank := by
  have cert := CompactRows.cover2_1568
  exact Stencil.NamedBank.empty cert

theorem row1082 : (packedStencil 2 1082).NamedBank := by
  have cert := CompactRows.cover2_1082
  have equal : gamma0betaModes.m1082.bad = Sparsegamma0betaPlan3.bad1082 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan3.codes1082 Sparsegamma0betaPlan3.d1082
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan3.ok1082

theorem row596 : (packedStencil 2 596).NamedBank := by
  have cert := CompactRows.cover2_596
  exact Stencil.NamedBank.empty cert

theorem row920 : (packedStencil 2 920).NamedBank := by
  have cert := CompactRows.cover2_920
  exact Stencil.NamedBank.empty cert

theorem row434 : (packedStencil 2 434).NamedBank := by
  have cert := CompactRows.cover2_434
  exact Stencil.NamedBank.empty cert

theorem row866 : (packedStencil 2 866).NamedBank := by
  have cert := CompactRows.cover2_866
  exact Stencil.NamedBank.empty cert

theorem row380 : (packedStencil 2 380).NamedBank := by
  have cert := CompactRows.cover2_380
  exact Stencil.NamedBank.empty cert

theorem row902 : (packedStencil 2 902).NamedBank := by
  have cert := CompactRows.cover2_902
  exact Stencil.NamedBank.empty cert

theorem row416 : (packedStencil 2 416).NamedBank := by
  have cert := CompactRows.cover2_416
  have equal : gamma0betaModes.m416.bad = Sparsegamma0betaPlan1.bad416 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan1.codes416 Sparsegamma0betaPlan1.d416
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan1.ok416

def codes : List ℕ := [106,52,1136,1568,1082,596,920,434,866,380,902,416]

theorem covered : ∀ w ∈ codes, (packedStencil 2 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row106
  · exact row52
  · exact row1136
  · exact row1568
  · exact row1082
  · exact row596
  · exact row920
  · exact row434
  · exact row866
  · exact row380
  · exact row902
  · exact row416

end Seven.GateCore.gamma0betaCompactBank12
