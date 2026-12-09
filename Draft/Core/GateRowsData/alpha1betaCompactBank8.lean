module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.AlphaScalarReading0
public import Draft.Core.GateRowsData.AlphaScalarReading1
public import Draft.Core.GateRowsData.AlphaScalarReading2
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan21
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan26
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan37
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan6
public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.alpha1betaTransportLevel1Read0
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.alpha1betaCompactBank8

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row922 : (packedStencil 1 922).NamedBank := by
  have cert := CompactRows.cover1_922
  exact Stencil.NamedBank.empty cert

theorem row436 : (packedStencil 1 436).NamedBank := by
  have cert := CompactRows.cover1_436
  exact Stencil.NamedBank.empty cert

theorem row1597 : (packedStencil 1 1597).NamedBank := by
  have cert := CompactRows.cover1_1597
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

theorem row1111 : (packedStencil 1 1111).NamedBank := by
  have cert := CompactRows.cover1_1111
  have equal : alpha1betaModes.m1111.bad = Sparsealpha1betaPlan21.bad1111 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan21.codes1111 Sparsealpha1betaPlan21.d1111
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan21.ok1111

theorem row625 : (packedStencil 1 625).NamedBank := by
  have cert := CompactRows.cover1_625
  exact SparsePlan.bank_fixed cert 135 (by decide +kernel) (by decide +kernel)

theorem row220 : (packedStencil 1 220).NamedBank := by
  have cert := CompactRows.cover1_220
  exact Stencil.NamedBank.empty cert

theorem row1066 : (packedStencil 1 1066).NamedBank := by
  have cert := CompactRows.cover1_1066
  have equal : alpha1betaModes.m1066.bad = Sparsealpha1betaPlan6.bad1066 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan6.codes1066 Sparsealpha1betaPlan6.d1066
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan6.ok1066

theorem row1795 : (packedStencil 1 1795).NamedBank := by
  have cert := CompactRows.cover1_1795
  have equal : alpha1betaModes.m1795.bad = Sparsealpha1betaPlan37.bad1795 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan37.codes1795 Sparsealpha1betaPlan37.d1795
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan37.ok1795

theorem row1309 : (packedStencil 1 1309).NamedBank := by
  have cert := CompactRows.cover1_1309
  have equal : alpha1betaModes.m1309.bad = Sparsealpha1betaPlan26.bad1309 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan26.codes1309 Sparsealpha1betaPlan26.d1309
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan26.ok1309

theorem row904 : (packedStencil 1 904).NamedBank := by
  have cert := CompactRows.cover1_904
  exact Stencil.NamedBank.empty cert

theorem row418 : (packedStencil 1 418).NamedBank := by
  have cert := CompactRows.cover1_418
  exact Stencil.NamedBank.empty cert

theorem row850 : (packedStencil 1 850).NamedBank := by
  have cert := CompactRows.cover1_850
  exact SparsePlan.bank_fixed cert 193 (by decide +kernel) (by decide +kernel)

def codes : List ℕ := [922,436,1597,1111,625,220,1066,1795,1309,904,418,850]

theorem covered : ∀ w ∈ codes, (packedStencil 1 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row922
  · exact row436
  · exact row1597
  · exact row1111
  · exact row625
  · exact row220
  · exact row1066
  · exact row1795
  · exact row1309
  · exact row904
  · exact row418
  · exact row850

end Seven.GateCore.alpha1betaCompactBank8
