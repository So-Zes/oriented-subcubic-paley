module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan10
public import Draft.Core.GateRowsData.alpha1betaRevModes
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read0
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read1
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read2
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read3
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read4
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel2Read0
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.alpha1betaRevCompactBank27

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row194 : (packedStencil 10 194).NamedBank := by
  have cert := CompactRows.cover10_194
  exact Stencil.NamedBank.empty cert

theorem row59 : (packedStencil 10 59).NamedBank := by
  have cert := CompactRows.cover10_59
  exact Stencil.NamedBank.empty cert

theorem row788 : (packedStencil 10 788).NamedBank := by
  have cert := CompactRows.cover10_788
  exact Stencil.NamedBank.empty cert

theorem row302 : (packedStencil 10 302).NamedBank := by
  have cert := CompactRows.cover10_302
  exact Stencil.NamedBank.empty cert

theorem row140 : (packedStencil 10 140).NamedBank := by
  have cert := CompactRows.cover10_140
  exact Stencil.NamedBank.empty cert

theorem row869 : (packedStencil 10 869).NamedBank := by
  have cert := CompactRows.cover10_869
  exact Stencil.NamedBank.empty cert

theorem row383 : (packedStencil 10 383).NamedBank := by
  have cert := CompactRows.cover10_383
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

theorem row824 : (packedStencil 10 824).NamedBank := by
  have cert := CompactRows.cover10_824
  exact Stencil.NamedBank.empty cert

theorem row1553 : (packedStencil 10 1553).NamedBank := by
  have cert := CompactRows.cover10_1553
  exact SparsePlan.bank_fixed cert 67 (by decide +kernel) (by decide +kernel)

theorem row338 : (packedStencil 10 338).NamedBank := by
  have cert := CompactRows.cover10_338
  exact Stencil.NamedBank.empty cert

theorem row1067 : (packedStencil 10 1067).NamedBank := by
  have cert := CompactRows.cover10_1067
  have equal : alpha1betaRevModes.m1067.bad = Sparsealpha1betaRevPlan10.bad1067 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan10.codes1067 Sparsealpha1betaRevPlan10.d1067
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan10.ok1067

theorem row581 : (packedStencil 10 581).NamedBank := by
  have cert := CompactRows.cover10_581
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

def codes : List ℕ := [194,59,788,302,140,869,383,824,1553,338,1067,581]

theorem covered : ∀ w ∈ codes, (packedStencil 10 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row194
  · exact row59
  · exact row788
  · exact row302
  · exact row140
  · exact row869
  · exact row383
  · exact row824
  · exact row1553
  · exact row338
  · exact row1067
  · exact row581

end Seven.GateCore.alpha1betaRevCompactBank27
