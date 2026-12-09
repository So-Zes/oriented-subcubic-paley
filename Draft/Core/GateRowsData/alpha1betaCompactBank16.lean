module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.AlphaScalarReading0
public import Draft.Core.GateRowsData.AlphaScalarReading1
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan0
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan6
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateRowsData.alpha1betaTransportLevel1Read0
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.alpha1betaCompactBank16

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row149 : (packedStencil 1 149).NamedBank := by
  have cert := CompactRows.cover1_149
  exact Stencil.NamedBank.empty cert

theorem row833 : (packedStencil 1 833).NamedBank := by
  have cert := CompactRows.cover1_833
  exact SparsePlan.bank_fixed cert 67 (by decide +kernel) (by decide +kernel)

theorem row347 : (packedStencil 1 347).NamedBank := by
  have cert := CompactRows.cover1_347
  exact SparsePlan.bank_fixed cert 67 (by decide +kernel) (by decide +kernel)

theorem row50 : (packedStencil 1 50).NamedBank := by
  have cert := CompactRows.cover1_50
  exact Stencil.NamedBank.empty cert

theorem row131 : (packedStencil 1 131).NamedBank := by
  have cert := CompactRows.cover1_131
  have equal : alpha1betaModes.m131.bad = Sparsealpha1betaPlan0.bad131 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan0.codes131 Sparsealpha1betaPlan0.d131
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan0.ok131

theorem row1061 : (packedStencil 1 1061).NamedBank := by
  have cert := CompactRows.cover1_1061
  have equal : alpha1betaModes.m1061.bad = Sparsealpha1betaPlan6.bad1061 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan6.codes1061 Sparsealpha1betaPlan6.d1061
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan6.ok1061

theorem row764 : (packedStencil 1 764).NamedBank := by
  have cert := CompactRows.cover1_764
  exact SparsePlan.bank_fixed cert 193 (by decide +kernel) (by decide +kernel)

theorem row278 : (packedStencil 1 278).NamedBank := by
  have cert := CompactRows.cover1_278
  exact Stencil.NamedBank.empty cert

theorem row845 : (packedStencil 1 845).NamedBank := by
  have cert := CompactRows.cover1_845
  exact SparsePlan.bank_fixed cert 67 (by decide +kernel) (by decide +kernel)

theorem row359 : (packedStencil 1 359).NamedBank := by
  have cert := CompactRows.cover1_359
  exact SparsePlan.bank_fixed cert 67 (by decide +kernel) (by decide +kernel)

theorem row746 : (packedStencil 1 746).NamedBank := by
  have cert := CompactRows.cover1_746
  exact Stencil.NamedBank.empty cert

theorem row260 : (packedStencil 1 260).NamedBank := by
  have cert := CompactRows.cover1_260
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [149,833,347,50,131,1061,764,278,845,359,746,260]

theorem covered : ∀ w ∈ codes, (packedStencil 1 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row149
  · exact row833
  · exact row347
  · exact row50
  · exact row131
  · exact row1061
  · exact row764
  · exact row278
  · exact row845
  · exact row359
  · exact row746
  · exact row260

end Seven.GateCore.alpha1betaCompactBank16
