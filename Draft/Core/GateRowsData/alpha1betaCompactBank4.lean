module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.AlphaScalarReading0
public import Draft.Core.GateRowsData.AlphaScalarReading1
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan10
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan17
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan2
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan3
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan6
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaTransportLevel1Read0
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.alpha1betaCompactBank4

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row906 : (packedStencil 1 906).NamedBank := by
  have cert := CompactRows.cover1_906
  exact Stencil.NamedBank.empty cert

theorem row420 : (packedStencil 1 420).NamedBank := by
  have cert := CompactRows.cover1_420
  exact Stencil.NamedBank.empty cert

theorem row1581 : (packedStencil 1 1581).NamedBank := by
  have cert := CompactRows.cover1_1581
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

theorem row1095 : (packedStencil 1 1095).NamedBank := by
  have cert := CompactRows.cover1_1095
  have equal : alpha1betaModes.m1095.bad = Sparsealpha1betaPlan17.bad1095 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan17.codes1095 Sparsealpha1betaPlan17.d1095
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan17.ok1095

theorem row609 : (packedStencil 1 609).NamedBank := by
  have cert := CompactRows.cover1_609
  have equal : alpha1betaModes.m609.bad = Sparsealpha1betaPlan3.bad609 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan3.codes609 Sparsealpha1betaPlan3.d609
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan3.ok609

theorem row204 : (packedStencil 1 204).NamedBank := by
  have cert := CompactRows.cover1_204
  exact Stencil.NamedBank.empty cert

theorem row879 : (packedStencil 1 879).NamedBank := by
  have cert := CompactRows.cover1_879
  have equal : alpha1betaModes.m879.bad = Sparsealpha1betaPlan6.bad879 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan6.codes879 Sparsealpha1betaPlan6.d879
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan6.ok879

theorem row393 : (packedStencil 1 393).NamedBank := by
  have cert := CompactRows.cover1_393
  have equal : alpha1betaModes.m393.bad = Sparsealpha1betaPlan2.bad393 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan2.codes393 Sparsealpha1betaPlan2.d393
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan2.ok393

theorem row1077 : (packedStencil 1 1077).NamedBank := by
  have cert := CompactRows.cover1_1077
  have equal : alpha1betaModes.m1077.bad = Sparsealpha1betaPlan10.bad1077 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan10.codes1077 Sparsealpha1betaPlan10.d1077
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan10.ok1077

theorem row780 : (packedStencil 1 780).NamedBank := by
  have cert := CompactRows.cover1_780
  exact Stencil.NamedBank.empty cert

theorem row294 : (packedStencil 1 294).NamedBank := by
  have cert := CompactRows.cover1_294
  exact Stencil.NamedBank.empty cert

theorem row861 : (packedStencil 1 861).NamedBank := by
  have cert := CompactRows.cover1_861
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

def codes : List ℕ := [906,420,1581,1095,609,204,879,393,1077,780,294,861]

theorem covered : ∀ w ∈ codes, (packedStencil 1 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row906
  · exact row420
  · exact row1581
  · exact row1095
  · exact row609
  · exact row204
  · exact row879
  · exact row393
  · exact row1077
  · exact row780
  · exact row294
  · exact row861

end Seven.GateCore.alpha1betaCompactBank4
