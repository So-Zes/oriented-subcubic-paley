module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.AlphaScalarReading0
public import Draft.Core.GateRowsData.AlphaScalarReading1
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan1
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan5
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan7
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateRowsData.alpha1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.alpha1betaTransportLevel2Read0
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.alpha1betaCompactBank15

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row302 : (packedStencil 1 302).NamedBank := by
  have cert := CompactRows.cover1_302
  exact Stencil.NamedBank.empty cert

theorem row869 : (packedStencil 1 869).NamedBank := by
  have cert := CompactRows.cover1_869
  exact Stencil.NamedBank.empty cert

theorem row383 : (packedStencil 1 383).NamedBank := by
  have cert := CompactRows.cover1_383
  exact SparsePlan.bank_fixed cert 67 (by decide +kernel) (by decide +kernel)

theorem row1553 : (packedStencil 1 1553).NamedBank := by
  have cert := CompactRows.cover1_1553
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

theorem row1067 : (packedStencil 1 1067).NamedBank := by
  have cert := CompactRows.cover1_1067
  have equal : alpha1betaModes.m1067.bad = Sparsealpha1betaPlan7.bad1067 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan7.codes1067 Sparsealpha1betaPlan7.d1067
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan7.ok1067

theorem row581 : (packedStencil 1 581).NamedBank := by
  have cert := CompactRows.cover1_581
  exact SparsePlan.bank_fixed cert 13 (by decide +kernel) (by decide +kernel)

theorem row176 : (packedStencil 1 176).NamedBank := by
  have cert := CompactRows.cover1_176
  exact Stencil.NamedBank.empty cert

theorem row770 : (packedStencil 1 770).NamedBank := by
  have cert := CompactRows.cover1_770
  exact Stencil.NamedBank.empty cert

theorem row284 : (packedStencil 1 284).NamedBank := by
  have cert := CompactRows.cover1_284
  exact Stencil.NamedBank.empty cert

theorem row851 : (packedStencil 1 851).NamedBank := by
  have cert := CompactRows.cover1_851
  have equal : alpha1betaModes.m851.bad = Sparsealpha1betaPlan5.bad851 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan5.codes851 Sparsealpha1betaPlan5.d851
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan5.ok851

theorem row365 : (packedStencil 1 365).NamedBank := by
  have cert := CompactRows.cover1_365
  have equal : alpha1betaModes.m365.bad = Sparsealpha1betaPlan1.bad365 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan1.codes365 Sparsealpha1betaPlan1.d365
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan1.ok365

theorem row68 : (packedStencil 1 68).NamedBank := by
  have cert := CompactRows.cover1_68
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [302,869,383,1553,1067,581,176,770,284,851,365,68]

theorem covered : ∀ w ∈ codes, (packedStencil 1 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row302
  · exact row869
  · exact row383
  · exact row1553
  · exact row1067
  · exact row581
  · exact row176
  · exact row770
  · exact row284
  · exact row851
  · exact row365
  · exact row68

end Seven.GateCore.alpha1betaCompactBank15
