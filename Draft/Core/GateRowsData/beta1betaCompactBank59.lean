module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan0
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan111
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan149
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan4
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan48
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read1
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read0
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank59

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row284 : (packedStencil 3 284).NamedBank := by
  have cert := CompactRows.cover3_284
  have equal : beta1betaModes.m284.bad = Sparsebeta1betaPlan4.bad284 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan4.codes284 Sparsebeta1betaPlan4.d284
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan4.ok284

theorem row122 : (packedStencil 3 122).NamedBank := by
  have cert := CompactRows.cover3_122
  have equal : beta1betaModes.m122.bad = Sparsebeta1betaPlan0.bad122 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan0.codes122 Sparsebeta1betaPlan0.d122
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan0.ok122

theorem row68 : (packedStencil 3 68).NamedBank := by
  have cert := CompactRows.cover3_68
  exact Stencil.NamedBank.empty cert

theorem row2210 : (packedStencil 3 2210).NamedBank := by
  have cert := CompactRows.cover3_2210
  have equal : beta1betaModes.m2210.bad = Sparsebeta1betaPlan111.bad2210 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan111.codes2210 Sparsebeta1betaPlan111.d2210
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan111.ok2210

theorem row752 : (packedStencil 3 752).NamedBank := by
  have cert := CompactRows.cover3_752
  have equal : beta1betaModes.m752.bad = Sparsebeta1betaPlan48.bad752 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan48.codes752 Sparsebeta1betaPlan48.d752
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan48.ok752

theorem row266 : (packedStencil 3 266).NamedBank := by
  have cert := CompactRows.cover3_266
  exact SparsePlan.bank_fixed cert 203 (by decide +kernel) (by decide +kernel)

theorem row104 : (packedStencil 3 104).NamedBank := by
  have cert := CompactRows.cover3_104
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

theorem row50 : (packedStencil 3 50).NamedBank := by
  have cert := CompactRows.cover3_50
  have equal : beta1betaModes.m50.bad = Sparsebeta1betaPlan0.bad50 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan0.codes50 Sparsebeta1betaPlan0.d50
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan0.ok50

theorem row2924 : (packedStencil 3 2924).NamedBank := by
  have cert := CompactRows.cover3_2924
  have equal : beta1betaModes.m2924.bad = Sparsebeta1betaPlan149.bad2924 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan149.codes2924 Sparsebeta1betaPlan149.d2924
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan149.ok2924

theorem row2438 : (packedStencil 3 2438).NamedBank := by
  have cert := CompactRows.cover3_2438
  exact SparsePlan.bank_fixed cert 193 (by decide +kernel) (by decide +kernel)

theorem row980 : (packedStencil 3 980).NamedBank := by
  have cert := CompactRows.cover3_980
  exact SparsePlan.bank_fixed cert 101 (by decide +kernel) (by decide +kernel)

theorem row2276 : (packedStencil 3 2276).NamedBank := by
  have cert := CompactRows.cover3_2276
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [284,122,68,2210,752,266,104,50,2924,2438,980,2276]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row284
  · exact row122
  · exact row68
  · exact row2210
  · exact row752
  · exact row266
  · exact row104
  · exact row50
  · exact row2924
  · exact row2438
  · exact row980
  · exact row2276

end Seven.GateCore.beta1betaCompactBank59
