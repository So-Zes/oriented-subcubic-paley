module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan130
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan142
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan15
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan183
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan212
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan55
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan85
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read1
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read0
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank15

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1011 : (packedStencil 3 1011).NamedBank := by
  have cert := CompactRows.cover3_1011
  have equal : beta1betaModes.m1011.bad = Sparsebeta1betaPlan55.bad1011 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan55.codes1011 Sparsebeta1betaPlan55.d1011
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan55.ok1011

theorem row3198 : (packedStencil 3 3198).NamedBank := by
  have cert := CompactRows.cover3_3198
  have equal : beta1betaModes.m3198.bad = Sparsebeta1betaPlan212.bad3198 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan212.codes3198 Sparsebeta1betaPlan212.d3198
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan212.ok3198

theorem row1740 : (packedStencil 3 1740).NamedBank := by
  have cert := CompactRows.cover3_1740
  exact SparsePlan.bank_fixed cert 45 (by decide +kernel) (by decide +kernel)

theorem row2712 : (packedStencil 3 2712).NamedBank := by
  have cert := CompactRows.cover3_2712
  have equal : beta1betaModes.m2712.bad = Sparsebeta1betaPlan142.bad2712 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan142.codes2712 Sparsebeta1betaPlan142.d2712
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan142.ok2712

theorem row1254 : (packedStencil 3 1254).NamedBank := by
  have cert := CompactRows.cover3_1254
  have equal : beta1betaModes.m1254.bad = Sparsebeta1betaPlan85.bad1254 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan85.codes1254 Sparsebeta1betaPlan85.d1254
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan85.ok1254

theorem row2307 : (packedStencil 3 2307).NamedBank := by
  have cert := CompactRows.cover3_2307
  exact SparsePlan.bank_fixed cert 11 (by decide +kernel) (by decide +kernel)

theorem row4494 : (packedStencil 3 4494).NamedBank := by
  have cert := CompactRows.cover3_4494
  exact SparsePlan.bank_fixed cert 237 (by decide +kernel) (by decide +kernel)

theorem row849 : (packedStencil 3 849).NamedBank := by
  have cert := CompactRows.cover3_849
  exact Stencil.NamedBank.empty cert

theorem row3036 : (packedStencil 3 3036).NamedBank := by
  have cert := CompactRows.cover3_3036
  have equal : beta1betaModes.m3036.bad = Sparsebeta1betaPlan183.bad3036 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan183.codes3036 Sparsebeta1betaPlan183.d3036
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan183.ok3036

theorem row1578 : (packedStencil 3 1578).NamedBank := by
  have cert := CompactRows.cover3_1578
  exact SparsePlan.bank_fixed cert 45 (by decide +kernel) (by decide +kernel)

theorem row363 : (packedStencil 3 363).NamedBank := by
  have cert := CompactRows.cover3_363
  have equal : beta1betaModes.m363.bad = Sparsebeta1betaPlan15.bad363 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan15.codes363 Sparsebeta1betaPlan15.d363
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan15.ok363

theorem row2550 : (packedStencil 3 2550).NamedBank := by
  have cert := CompactRows.cover3_2550
  have equal : beta1betaModes.m2550.bad = Sparsebeta1betaPlan130.bad2550 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan130.codes2550 Sparsebeta1betaPlan130.d2550
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan130.ok2550

def codes : List ℕ := [1011,3198,1740,2712,1254,2307,4494,849,3036,1578,363,2550]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1011
  · exact row3198
  · exact row1740
  · exact row2712
  · exact row1254
  · exact row2307
  · exact row4494
  · exact row849
  · exact row3036
  · exact row1578
  · exact row363
  · exact row2550

end Seven.GateCore.beta1betaCompactBank15
