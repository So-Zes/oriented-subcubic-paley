module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.AlphaScalarReading0
public import Draft.Core.GateRowsData.AlphaScalarReading1
public import Draft.Core.GateRowsData.AlphaScalarReading2
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan19
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan2
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan27
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan38
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaTransportLevel1Read0
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.alpha1betaCompactBank3

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1101 : (packedStencil 1 1101).NamedBank := by
  have cert := CompactRows.cover1_1101
  have equal : alpha1betaModes.m1101.bad = Sparsealpha1betaPlan19.bad1101 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan19.codes1101 Sparsealpha1betaPlan19.d1101
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan19.ok1101

theorem row615 : (packedStencil 1 615).NamedBank := by
  have cert := CompactRows.cover1_615
  exact SparsePlan.bank_fixed cert 13 (by decide +kernel) (by decide +kernel)

theorem row210 : (packedStencil 1 210).NamedBank := by
  have cert := CompactRows.cover1_210
  exact Stencil.NamedBank.empty cert

theorem row804 : (packedStencil 1 804).NamedBank := by
  have cert := CompactRows.cover1_804
  exact Stencil.NamedBank.empty cert

theorem row318 : (packedStencil 1 318).NamedBank := by
  have cert := CompactRows.cover1_318
  exact Stencil.NamedBank.empty cert

theorem row885 : (packedStencil 1 885).NamedBank := by
  have cert := CompactRows.cover1_885
  exact SparsePlan.bank_fixed cert 101 (by decide +kernel) (by decide +kernel)

theorem row399 : (packedStencil 1 399).NamedBank := by
  have cert := CompactRows.cover1_399
  have equal : alpha1betaModes.m399.bad = Sparsealpha1betaPlan2.bad399 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan2.codes399 Sparsealpha1betaPlan2.d399
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan2.ok399

theorem row1140 : (packedStencil 1 1140).NamedBank := by
  have cert := CompactRows.cover1_1140
  exact Stencil.NamedBank.empty cert

theorem row924 : (packedStencil 1 924).NamedBank := by
  have cert := CompactRows.cover1_924
  exact Stencil.NamedBank.empty cert

theorem row438 : (packedStencil 1 438).NamedBank := by
  have cert := CompactRows.cover1_438
  exact Stencil.NamedBank.empty cert

theorem row1797 : (packedStencil 1 1797).NamedBank := by
  have cert := CompactRows.cover1_1797
  have equal : alpha1betaModes.m1797.bad = Sparsealpha1betaPlan38.bad1797 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan38.codes1797 Sparsealpha1betaPlan38.d1797
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan38.ok1797

theorem row1311 : (packedStencil 1 1311).NamedBank := by
  have cert := CompactRows.cover1_1311
  have equal : alpha1betaModes.m1311.bad = Sparsealpha1betaPlan27.bad1311 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan27.codes1311 Sparsealpha1betaPlan27.d1311
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan27.ok1311

def codes : List ℕ := [1101,615,210,804,318,885,399,1140,924,438,1797,1311]

theorem covered : ∀ w ∈ codes, (packedStencil 1 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1101
  · exact row615
  · exact row210
  · exact row804
  · exact row318
  · exact row885
  · exact row399
  · exact row1140
  · exact row924
  · exact row438
  · exact row1797
  · exact row1311

end Seven.GateCore.alpha1betaCompactBank3
