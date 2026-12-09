module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan0
public import Draft.Core.GateRowsData.alpha1betaRevModes
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read0
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read1
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read2
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel2Read0
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.alpha1betaRevCompactBank30

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row62 : (packedStencil 10 62).NamedBank := by
  have cert := CompactRows.cover10_62
  exact Stencil.NamedBank.empty cert

theorem row143 : (packedStencil 10 143).NamedBank := by
  have cert := CompactRows.cover10_143
  exact Stencil.NamedBank.empty cert

theorem row746 : (packedStencil 10 746).NamedBank := by
  have cert := CompactRows.cover10_746
  exact Stencil.NamedBank.empty cert

theorem row260 : (packedStencil 10 260).NamedBank := by
  have cert := CompactRows.cover10_260
  exact Stencil.NamedBank.empty cert

theorem row98 : (packedStencil 10 98).NamedBank := by
  have cert := CompactRows.cover10_98
  exact Stencil.NamedBank.empty cert

theorem row827 : (packedStencil 10 827).NamedBank := by
  have cert := CompactRows.cover10_827
  exact Stencil.NamedBank.empty cert

theorem row341 : (packedStencil 10 341).NamedBank := by
  have cert := CompactRows.cover10_341
  exact SparsePlan.bank_fixed cert 67 (by decide +kernel) (by decide +kernel)

theorem row44 : (packedStencil 10 44).NamedBank := by
  have cert := CompactRows.cover10_44
  exact Stencil.NamedBank.empty cert

theorem row125 : (packedStencil 10 125).NamedBank := by
  have cert := CompactRows.cover10_125
  have equal : alpha1betaRevModes.m125.bad = Sparsealpha1betaRevPlan0.bad125 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan0.codes125 Sparsealpha1betaRevPlan0.d125
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan0.ok125

theorem row26 : (packedStencil 10 26).NamedBank := by
  have cert := CompactRows.cover10_26
  exact Stencil.NamedBank.empty cert

theorem row107 : (packedStencil 10 107).NamedBank := by
  have cert := CompactRows.cover10_107
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [62,143,746,260,98,827,341,44,125,26,107]

theorem covered : ∀ w ∈ codes, (packedStencil 10 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row62
  · exact row143
  · exact row746
  · exact row260
  · exact row98
  · exact row827
  · exact row341
  · exact row44
  · exact row125
  · exact row26
  · exact row107

end Seven.GateCore.alpha1betaRevCompactBank30
