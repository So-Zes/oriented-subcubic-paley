module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.AlphaScalarReading0
public import Draft.Core.GateRowsData.AlphaScalarReading1
public import Draft.Core.GateRowsData.AlphaScalarReading2
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan1
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan25
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan36
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan5
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.alpha1betaTransportLevel2Read0
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.alpha1betaCompactBank10

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row184 : (packedStencil 1 184).NamedBank := by
  have cert := CompactRows.cover1_184
  exact Stencil.NamedBank.empty cert

theorem row778 : (packedStencil 1 778).NamedBank := by
  have cert := CompactRows.cover1_778
  exact Stencil.NamedBank.empty cert

theorem row292 : (packedStencil 1 292).NamedBank := by
  have cert := CompactRows.cover1_292
  exact Stencil.NamedBank.empty cert

theorem row859 : (packedStencil 1 859).NamedBank := by
  have cert := CompactRows.cover1_859
  have equal : alpha1betaModes.m859.bad = Sparsealpha1betaPlan5.bad859 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan5.codes859 Sparsealpha1betaPlan5.d859
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan5.ok859

theorem row373 : (packedStencil 1 373).NamedBank := by
  have cert := CompactRows.cover1_373
  have equal : alpha1betaModes.m373.bad = Sparsealpha1betaPlan1.bad373 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan1.codes373 Sparsealpha1betaPlan1.d373
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan1.ok373

theorem row76 : (packedStencil 1 76).NamedBank := by
  have cert := CompactRows.cover1_76
  exact Stencil.NamedBank.empty cert

theorem row157 : (packedStencil 1 157).NamedBank := by
  have cert := CompactRows.cover1_157
  exact SparsePlan.bank_fixed cert 105 (by decide +kernel) (by decide +kernel)

theorem row1789 : (packedStencil 1 1789).NamedBank := by
  have cert := CompactRows.cover1_1789
  have equal : alpha1betaModes.m1789.bad = Sparsealpha1betaPlan36.bad1789 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan36.codes1789 Sparsealpha1betaPlan36.d1789
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan36.ok1789

theorem row1303 : (packedStencil 1 1303).NamedBank := by
  have cert := CompactRows.cover1_1303
  have equal : alpha1betaModes.m1303.bad = Sparsealpha1betaPlan25.bad1303 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan25.codes1303 Sparsealpha1betaPlan25.d1303
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan25.ok1303

theorem row898 : (packedStencil 1 898).NamedBank := by
  have cert := CompactRows.cover1_898
  exact Stencil.NamedBank.empty cert

theorem row412 : (packedStencil 1 412).NamedBank := by
  have cert := CompactRows.cover1_412
  exact Stencil.NamedBank.empty cert

theorem row1573 : (packedStencil 1 1573).NamedBank := by
  have cert := CompactRows.cover1_1573
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

def codes : List ℕ := [184,778,292,859,373,76,157,1789,1303,898,412,1573]

theorem covered : ∀ w ∈ codes, (packedStencil 1 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row184
  · exact row778
  · exact row292
  · exact row859
  · exact row373
  · exact row76
  · exact row157
  · exact row1789
  · exact row1303
  · exact row898
  · exact row412
  · exact row1573

end Seven.GateCore.alpha1betaCompactBank10
