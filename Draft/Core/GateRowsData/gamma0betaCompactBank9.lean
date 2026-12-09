module

public import Draft.Core.GateRowsData.PublishedTetraForks
public import Draft.Core.GateSparsePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan1
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan3
public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Compact2Level0Part0
public import Draft.Core.GateRowsData.Compact2Level0Part2
public import Draft.Core.GateRowsData.Compact2Level0Part3
public import Draft.Core.GateRowsData.Compact2Level0Part4
public import Draft.Core.GateRowsData.Compact2Level0Part5
public import Draft.Core.GateRowsData.Compact2Level1Part0
public import Draft.Core.GateRowsData.Compact2Level1Part1
public import Draft.Core.GateRowsData.Compact2Level1Part2
public import Draft.Core.GateRowsData.Compact2Level1Part3
public import Draft.Core.GateRowsData.Compact2Level1Part4
public import Draft.Core.GateRowsData.Compact2Level1Part5
public import Draft.Core.GateRowsData.Compact2Level1Part6
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan0
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan2
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.gamma0betaCompactBank9

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1066 : (packedStencil 2 1066).NamedBank := by
  have cert := CompactRows.cover2_1066
  have equal : gamma0betaModes.m1066.bad = Sparsegamma0betaPlan3.bad1066 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan3.codes1066 Sparsegamma0betaPlan3.d1066
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan3.ok1066

theorem row580 : (packedStencil 2 580).NamedBank := by
  have cert := CompactRows.cover2_580
  exact Stencil.NamedBank.empty cert

theorem row904 : (packedStencil 2 904).NamedBank := by
  have cert := CompactRows.cover2_904
  exact Stencil.NamedBank.empty cert

theorem row418 : (packedStencil 2 418).NamedBank := by
  have cert := CompactRows.cover2_418
  exact Stencil.NamedBank.empty cert

theorem row121 : (packedStencil 2 121).NamedBank :=
  PublishedTetraForks.ordinary

theorem row850 : (packedStencil 2 850).NamedBank := by
  have cert := CompactRows.cover2_850
  have equal : gamma0betaModes.m850.bad = Sparsegamma0betaPlan3.bad850 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan3.codes850 Sparsegamma0betaPlan3.d850
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan3.ok850

theorem row364 : (packedStencil 2 364).NamedBank := by
  have cert := CompactRows.cover2_364
  have equal : gamma0betaModes.m364.bad = Sparsegamma0betaPlan1.bad364 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan1.codes364 Sparsegamma0betaPlan1.d364
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan1.ok364

theorem row202 : (packedStencil 2 202).NamedBank := by
  have cert := CompactRows.cover2_202
  exact Stencil.NamedBank.empty cert

theorem row796 : (packedStencil 2 796).NamedBank := by
  have cert := CompactRows.cover2_796
  have equal : gamma0betaModes.m796.bad = Sparsegamma0betaPlan2.bad796 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan2.codes796 Sparsegamma0betaPlan2.d796
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan2.ok796

theorem row310 : (packedStencil 2 310).NamedBank := by
  have cert := CompactRows.cover2_310
  have equal : gamma0betaModes.m310.bad = Sparsegamma0betaPlan0.bad310 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan0.codes310 Sparsegamma0betaPlan0.d310
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan0.ok310

theorem row148 : (packedStencil 2 148).NamedBank := by
  have cert := CompactRows.cover2_148
  exact Stencil.NamedBank.empty cert

theorem row832 : (packedStencil 2 832).NamedBank := by
  have cert := CompactRows.cover2_832
  have equal : gamma0betaModes.m832.bad = Sparsegamma0betaPlan2.bad832 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan2.codes832 Sparsegamma0betaPlan2.d832
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan2.ok832

def codes : List ℕ := [1066,580,904,418,121,850,364,202,796,310,148,832]

theorem covered : ∀ w ∈ codes, (packedStencil 2 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1066
  · exact row580
  · exact row904
  · exact row418
  · exact row121
  · exact row850
  · exact row364
  · exact row202
  · exact row796
  · exact row310
  · exact row148
  · exact row832

end Seven.GateCore.gamma0betaCompactBank9
