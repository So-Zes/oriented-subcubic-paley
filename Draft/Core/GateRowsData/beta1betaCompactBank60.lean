module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan0
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan3
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan48
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan49
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel3Read0
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank60

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row818 : (packedStencil 3 818).NamedBank := by
  have cert := CompactRows.cover3_818
  have equal : beta1betaModes.m818.bad = Sparsebeta1betaPlan49.bad818 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan49.codes818 Sparsebeta1betaPlan49.d818
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan49.ok818

theorem row2222 : (packedStencil 3 2222).NamedBank := by
  have cert := CompactRows.cover3_2222
  exact SparsePlan.bank_fixed cert 101 (by decide +kernel) (by decide +kernel)

theorem row764 : (packedStencil 3 764).NamedBank := by
  have cert := CompactRows.cover3_764
  have equal : beta1betaModes.m764.bad = Sparsebeta1betaPlan48.bad764 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan48.codes764 Sparsebeta1betaPlan48.d764
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan48.ok764

theorem row278 : (packedStencil 3 278).NamedBank := by
  have cert := CompactRows.cover3_278
  have equal : beta1betaModes.m278.bad = Sparsebeta1betaPlan3.bad278 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan3.codes278 Sparsebeta1betaPlan3.d278
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan3.ok278

theorem row116 : (packedStencil 3 116).NamedBank := by
  have cert := CompactRows.cover3_116
  have equal : beta1betaModes.m116.bad = Sparsebeta1betaPlan0.bad116 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan0.codes116 Sparsebeta1betaPlan0.d116
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan0.ok116

theorem row2204 : (packedStencil 3 2204).NamedBank := by
  have cert := CompactRows.cover3_2204
  exact SparsePlan.bank_fixed cert 227 (by decide +kernel) (by decide +kernel)

theorem row746 : (packedStencil 3 746).NamedBank := by
  have cert := CompactRows.cover3_746
  exact SparsePlan.bank_fixed cert 101 (by decide +kernel) (by decide +kernel)

theorem row260 : (packedStencil 3 260).NamedBank := by
  have cert := CompactRows.cover3_260
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

theorem row98 : (packedStencil 3 98).NamedBank := by
  have cert := CompactRows.cover3_98
  exact SparsePlan.bank_fixed cert 71 (by decide +kernel) (by decide +kernel)

theorem row44 : (packedStencil 3 44).NamedBank := by
  have cert := CompactRows.cover3_44
  exact SparsePlan.bank_fixed cert 71 (by decide +kernel) (by decide +kernel)

def codes : List ℕ := [818,2222,764,278,116,2204,746,260,98,44]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row818
  · exact row2222
  · exact row764
  · exact row278
  · exact row116
  · exact row2204
  · exact row746
  · exact row260
  · exact row98
  · exact row44

end Seven.GateCore.beta1betaCompactBank60
