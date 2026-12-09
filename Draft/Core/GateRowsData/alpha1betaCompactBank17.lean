module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.AlphaScalarReading0
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan0
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateRowsData.alpha1betaTransportLevel1Read0
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.alpha1betaCompactBank17

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row827 : (packedStencil 1 827).NamedBank := by
  have cert := CompactRows.cover1_827
  exact Stencil.NamedBank.empty cert

theorem row341 : (packedStencil 1 341).NamedBank := by
  have cert := CompactRows.cover1_341
  exact SparsePlan.bank_fixed cert 67 (by decide +kernel) (by decide +kernel)

theorem row44 : (packedStencil 1 44).NamedBank := by
  have cert := CompactRows.cover1_44
  exact Stencil.NamedBank.empty cert

theorem row125 : (packedStencil 1 125).NamedBank := by
  have cert := CompactRows.cover1_125
  have equal : alpha1betaModes.m125.bad = Sparsealpha1betaPlan0.bad125 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan0.codes125 Sparsealpha1betaPlan0.d125
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan0.ok125

def codes : List ℕ := [827,341,44,125]

theorem covered : ∀ w ∈ codes, (packedStencil 1 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact row827
  · exact row341
  · exact row44
  · exact row125

end Seven.GateCore.alpha1betaCompactBank17
