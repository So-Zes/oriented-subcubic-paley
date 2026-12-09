module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.AlphaScalarReading0
public import Draft.Core.GateRowsData.AlphaScalarReading1
public import Draft.Core.GateRowsData.AlphaScalarReading2
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan23
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan28
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan32
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan35
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan39
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan4
public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaTransportLevel1Read0
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.alpha1betaCompactBank2

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1335 : (packedStencil 1 1335).NamedBank := by
  have cert := CompactRows.cover1_1335
  have equal : alpha1betaModes.m1335.bad = Sparsealpha1betaPlan32.bad1335 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan32.codes1335 Sparsealpha1betaPlan32.d1335
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan32.ok1335

theorem row930 : (packedStencil 1 930).NamedBank := by
  have cert := CompactRows.cover1_930
  exact Stencil.NamedBank.empty cert

theorem row444 : (packedStencil 1 444).NamedBank := by
  have cert := CompactRows.cover1_444
  exact Stencil.NamedBank.empty cert

theorem row1605 : (packedStencil 1 1605).NamedBank := by
  have cert := CompactRows.cover1_1605
  have equal : alpha1betaModes.m1605.bad = Sparsealpha1betaPlan35.bad1605 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan35.codes1605 Sparsealpha1betaPlan35.d1605
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan35.ok1605

theorem row1119 : (packedStencil 1 1119).NamedBank := by
  have cert := CompactRows.cover1_1119
  have equal : alpha1betaModes.m1119.bad = Sparsealpha1betaPlan23.bad1119 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan23.codes1119 Sparsealpha1betaPlan23.d1119
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan23.ok1119

theorem row633 : (packedStencil 1 633).NamedBank := by
  have cert := CompactRows.cover1_633
  have equal : alpha1betaModes.m633.bad = Sparsealpha1betaPlan4.bad633 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan4.codes633 Sparsealpha1betaPlan4.d633
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan4.ok633

theorem row228 : (packedStencil 1 228).NamedBank := by
  have cert := CompactRows.cover1_228
  exact Stencil.NamedBank.empty cert

theorem row1803 : (packedStencil 1 1803).NamedBank := by
  have cert := CompactRows.cover1_1803
  have equal : alpha1betaModes.m1803.bad = Sparsealpha1betaPlan39.bad1803 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan39.codes1803 Sparsealpha1betaPlan39.d1803
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan39.ok1803

theorem row1317 : (packedStencil 1 1317).NamedBank := by
  have cert := CompactRows.cover1_1317
  have equal : alpha1betaModes.m1317.bad = Sparsealpha1betaPlan28.bad1317 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan28.codes1317 Sparsealpha1betaPlan28.d1317
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan28.ok1317

theorem row912 : (packedStencil 1 912).NamedBank := by
  have cert := CompactRows.cover1_912
  exact Stencil.NamedBank.empty cert

theorem row426 : (packedStencil 1 426).NamedBank := by
  have cert := CompactRows.cover1_426
  exact Stencil.NamedBank.empty cert

theorem row1587 : (packedStencil 1 1587).NamedBank := by
  have cert := CompactRows.cover1_1587
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

def codes : List ℕ := [1335,930,444,1605,1119,633,228,1803,1317,912,426,1587]

theorem covered : ∀ w ∈ codes, (packedStencil 1 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1335
  · exact row930
  · exact row444
  · exact row1605
  · exact row1119
  · exact row633
  · exact row228
  · exact row1803
  · exact row1317
  · exact row912
  · exact row426
  · exact row1587

end Seven.GateCore.alpha1betaCompactBank2
