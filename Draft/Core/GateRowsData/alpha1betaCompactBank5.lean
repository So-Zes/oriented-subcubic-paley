module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.AlphaScalarReading0
public import Draft.Core.GateRowsData.AlphaScalarReading1
public import Draft.Core.GateRowsData.AlphaScalarReading2
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan13
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan24
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan34
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan45
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.alpha1betaCompactBank5

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row375 : (packedStencil 1 375).NamedBank := by
  have cert := CompactRows.cover1_375
  exact SparsePlan.bank_fixed cert 135 (by decide +kernel) (by decide +kernel)

theorem row1648 : (packedStencil 1 1648).NamedBank := by
  have cert := CompactRows.cover1_1648
  exact Stencil.NamedBank.empty cert

theorem row1162 : (packedStencil 1 1162).NamedBank := by
  have cert := CompactRows.cover1_1162
  have equal : alpha1betaModes.m1162.bad = Sparsealpha1betaPlan24.bad1162 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan24.codes1162 Sparsealpha1betaPlan24.d1162
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan24.ok1162

theorem row676 : (packedStencil 1 676).NamedBank := by
  have cert := CompactRows.cover1_676
  exact Stencil.NamedBank.empty cert

theorem row1837 : (packedStencil 1 1837).NamedBank := by
  have cert := CompactRows.cover1_1837
  have equal : alpha1betaModes.m1837.bad = Sparsealpha1betaPlan45.bad1837 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan45.codes1837 Sparsealpha1betaPlan45.d1837
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan45.ok1837

theorem row1351 : (packedStencil 1 1351).NamedBank := by
  have cert := CompactRows.cover1_1351
  have equal : alpha1betaModes.m1351.bad = Sparsealpha1betaPlan34.bad1351 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan34.codes1351 Sparsealpha1betaPlan34.d1351
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan34.ok1351

theorem row946 : (packedStencil 1 946).NamedBank := by
  have cert := CompactRows.cover1_946
  exact Stencil.NamedBank.empty cert

theorem row460 : (packedStencil 1 460).NamedBank := by
  have cert := CompactRows.cover1_460
  exact Stencil.NamedBank.empty cert

theorem row1630 : (packedStencil 1 1630).NamedBank := by
  have cert := CompactRows.cover1_1630
  exact Stencil.NamedBank.empty cert

theorem row1144 : (packedStencil 1 1144).NamedBank := by
  have cert := CompactRows.cover1_1144
  exact SparsePlan.bank_fixed cert 135 (by decide +kernel) (by decide +kernel)

theorem row658 : (packedStencil 1 658).NamedBank := by
  have cert := CompactRows.cover1_658
  exact SparsePlan.bank_fixed cert 135 (by decide +kernel) (by decide +kernel)

theorem row1090 : (packedStencil 1 1090).NamedBank := by
  have cert := CompactRows.cover1_1090
  have equal : alpha1betaModes.m1090.bad = Sparsealpha1betaPlan13.bad1090 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan13.codes1090 Sparsealpha1betaPlan13.d1090
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan13.ok1090

def codes : List ℕ := [375,1648,1162,676,1837,1351,946,460,1630,1144,658,1090]

theorem covered : ∀ w ∈ codes, (packedStencil 1 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row375
  · exact row1648
  · exact row1162
  · exact row676
  · exact row1837
  · exact row1351
  · exact row946
  · exact row460
  · exact row1630
  · exact row1144
  · exact row658
  · exact row1090

end Seven.GateCore.alpha1betaCompactBank5
