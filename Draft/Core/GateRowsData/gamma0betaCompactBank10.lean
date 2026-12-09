module

public import Draft.Core.GateSparseChart
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan0
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan2
public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Compact2Level0Part0
public import Draft.Core.GateRowsData.Compact2Level0Part1
public import Draft.Core.GateRowsData.Compact2Level0Part2
public import Draft.Core.GateRowsData.Compact2Level0Part4
public import Draft.Core.GateRowsData.Compact2Level0Part5
public import Draft.Core.GateRowsData.Compact2Level1Part0
public import Draft.Core.GateRowsData.Compact2Level1Part1
public import Draft.Core.GateRowsData.Compact2Level1Part2
public import Draft.Core.GateRowsData.Compact2Level1Part3
public import Draft.Core.GateRowsData.Compact2Level1Part4
public import Draft.Core.GateRowsData.Compact2Level1Part5
public import Draft.Core.GateRowsData.Compact2Level1Part8
public import Draft.Core.GateSinglePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.gamma0betaCompactBank10

open GateBits GateTable

theorem row346 : (packedStencil 2 346).NamedBank := by
  have cert := CompactRows.cover2_346
  have equal : gamma0betaModes.m346.bad = Sparsegamma0betaPlan0.bad346 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan0.codes346 Sparsegamma0betaPlan0.d346
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan0.ok346

theorem row184 : (packedStencil 2 184).NamedBank := by
  have cert := CompactRows.cover2_184
  exact Stencil.NamedBank.empty cert

theorem row778 : (packedStencil 2 778).NamedBank := by
  have cert := CompactRows.cover2_778
  have equal : gamma0betaModes.m778.bad = Sparsegamma0betaPlan2.bad778 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan2.codes778 Sparsegamma0betaPlan2.d778
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan2.ok778

theorem row292 : (packedStencil 2 292).NamedBank := by
  have cert := CompactRows.cover2_292
  have equal : gamma0betaModes.m292.bad = Sparsegamma0betaPlan0.bad292 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan0.codes292 Sparsegamma0betaPlan0.d292
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan0.ok292

theorem row130 : (packedStencil 2 130).NamedBank := by
  have cert := CompactRows.cover2_130
  have equal : gamma0betaModes.m130.bad = Sparsegamma0betaPlan0.bad130 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan0.codes130 Sparsegamma0betaPlan0.d130
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan0.ok130

theorem row76 : (packedStencil 2 76).NamedBank := by
  have cert := CompactRows.cover2_76
  exact Stencil.NamedBank.empty cert

theorem row1546 : (packedStencil 2 1546).NamedBank := by
  have cert := CompactRows.cover2_1546
  exact Stencil.NamedBank.empty cert

theorem row1060 : (packedStencil 2 1060).NamedBank := by
  have cert := CompactRows.cover2_1060
  exact Stencil.NamedBank.empty cert

theorem row574 : (packedStencil 2 574).NamedBank := by
  have cert := CompactRows.cover2_574
  exact Stencil.NamedBank.empty cert

theorem row898 : (packedStencil 2 898).NamedBank := by
  have cert := CompactRows.cover2_898
  exact Stencil.NamedBank.empty cert

theorem row412 : (packedStencil 2 412).NamedBank := by
  have cert := CompactRows.cover2_412
  exact Stencil.NamedBank.empty cert

theorem row844 : (packedStencil 2 844).NamedBank := by
  have cert := CompactRows.cover2_844
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [346,184,778,292,130,76,1546,1060,574,898,412,844]

theorem covered : ∀ w ∈ codes, (packedStencil 2 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row346
  · exact row184
  · exact row778
  · exact row292
  · exact row130
  · exact row76
  · exact row1546
  · exact row1060
  · exact row574
  · exact row898
  · exact row412
  · exact row844

end Seven.GateCore.gamma0betaCompactBank10
