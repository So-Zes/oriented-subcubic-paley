module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan3
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan33
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan44
public import Draft.Core.GateRowsData.Sparsealpha1betaRevPlan9
public import Draft.Core.GateRowsData.alpha1betaRevModes
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read0
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read1
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read2
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read3
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel1Read4
public import Draft.Core.GateRowsData.alpha1betaRevTransportLevel2Read0
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.alpha1betaRevCompactBank16

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row220 : (packedStencil 10 220).NamedBank := by
  have cert := CompactRows.cover10_220
  exact Stencil.NamedBank.empty cert

theorem row823 : (packedStencil 10 823).NamedBank := by
  have cert := CompactRows.cover10_823
  exact Stencil.NamedBank.empty cert

theorem row1552 : (packedStencil 10 1552).NamedBank := by
  have cert := CompactRows.cover10_1552
  exact Stencil.NamedBank.empty cert

theorem row337 : (packedStencil 10 337).NamedBank := by
  have cert := CompactRows.cover10_337
  exact Stencil.NamedBank.empty cert

theorem row1066 : (packedStencil 10 1066).NamedBank := by
  have cert := CompactRows.cover10_1066
  have equal : alpha1betaRevModes.m1066.bad = Sparsealpha1betaRevPlan9.bad1066 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan9.codes1066 Sparsealpha1betaRevPlan9.d1066
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan9.ok1066

theorem row1795 : (packedStencil 10 1795).NamedBank := by
  have cert := CompactRows.cover10_1795
  have equal : alpha1betaRevModes.m1795.bad = Sparsealpha1betaRevPlan44.bad1795 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan44.codes1795 Sparsealpha1betaRevPlan44.d1795
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan44.ok1795

theorem row580 : (packedStencil 10 580).NamedBank := by
  have cert := CompactRows.cover10_580
  have equal : alpha1betaRevModes.m580.bad = Sparsealpha1betaRevPlan3.bad580 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan3.codes580 Sparsealpha1betaRevPlan3.d580
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan3.ok580

theorem row1309 : (packedStencil 10 1309).NamedBank := by
  have cert := CompactRows.cover10_1309
  have equal : alpha1betaRevModes.m1309.bad = Sparsealpha1betaRevPlan33.bad1309 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaRevPlan33.codes1309 Sparsealpha1betaRevPlan33.d1309
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaRevPlan33.ok1309

theorem row175 : (packedStencil 10 175).NamedBank := by
  have cert := CompactRows.cover10_175
  exact Stencil.NamedBank.empty cert

theorem row904 : (packedStencil 10 904).NamedBank := by
  have cert := CompactRows.cover10_904
  exact Stencil.NamedBank.empty cert

theorem row418 : (packedStencil 10 418).NamedBank := by
  have cert := CompactRows.cover10_418
  exact Stencil.NamedBank.empty cert

theorem row121 : (packedStencil 10 121).NamedBank := by
  have cert := CompactRows.cover10_121
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [220,823,1552,337,1066,1795,580,1309,175,904,418,121]

theorem covered : ∀ w ∈ codes, (packedStencil 10 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row220
  · exact row823
  · exact row1552
  · exact row337
  · exact row1066
  · exact row1795
  · exact row580
  · exact row1309
  · exact row175
  · exact row904
  · exact row418
  · exact row121

end Seven.GateCore.alpha1betaRevCompactBank16
