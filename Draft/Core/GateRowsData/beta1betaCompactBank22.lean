module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan118
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan141
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan203
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan22
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan248
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan300
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read1
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read4
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read1
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank22

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2490 : (packedStencil 3 2490).NamedBank := by
  have cert := CompactRows.cover3_2490
  have equal : beta1betaModes.m2490.bad = Sparsebeta1betaPlan118.bad2490 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan118.codes2490 Sparsebeta1betaPlan118.d2490
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan118.ok2490

theorem row1032 : (packedStencil 3 1032).NamedBank := by
  have cert := CompactRows.cover3_1032
  exact SparsePlan.bank_fixed cert 169 (by decide +kernel) (by decide +kernel)

theorem row2328 : (packedStencil 3 2328).NamedBank := by
  have cert := CompactRows.cover3_2328
  exact Stencil.NamedBank.empty cert

theorem row870 : (packedStencil 3 870).NamedBank := by
  have cert := CompactRows.cover3_870
  exact SparsePlan.bank_fixed cert 193 (by decide +kernel) (by decide +kernel)

theorem row384 : (packedStencil 3 384).NamedBank := by
  have cert := CompactRows.cover3_384
  have equal : beta1betaModes.m384.bad = Sparsebeta1betaPlan22.bad384 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan22.codes384 Sparsebeta1betaPlan22.d384
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan22.ok384

theorem row5118 : (packedStencil 3 5118).NamedBank := by
  have cert := CompactRows.cover3_5118
  have equal : beta1betaModes.m5118.bad = Sparsebeta1betaPlan300.bad5118 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan300.codes5118 Sparsebeta1betaPlan300.d5118
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan300.ok5118

theorem row3660 : (packedStencil 3 3660).NamedBank := by
  have cert := CompactRows.cover3_3660
  have equal : beta1betaModes.m3660.bad = Sparsebeta1betaPlan248.bad3660 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan248.codes3660 Sparsebeta1betaPlan248.d3660
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan248.ok3660

theorem row4632 : (packedStencil 3 4632).NamedBank := by
  have cert := CompactRows.cover3_4632
  exact SparsePlan.bank_fixed cert 227 (by decide +kernel) (by decide +kernel)

theorem row3174 : (packedStencil 3 3174).NamedBank := by
  have cert := CompactRows.cover3_3174
  have equal : beta1betaModes.m3174.bad = Sparsebeta1betaPlan203.bad3174 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan203.codes3174 Sparsebeta1betaPlan203.d3174
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan203.ok3174

theorem row1716 : (packedStencil 3 1716).NamedBank := by
  have cert := CompactRows.cover3_1716
  exact SparsePlan.bank_fixed cert 45 (by decide +kernel) (by decide +kernel)

theorem row2688 : (packedStencil 3 2688).NamedBank := by
  have cert := CompactRows.cover3_2688
  have equal : beta1betaModes.m2688.bad = Sparsebeta1betaPlan141.bad2688 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan141.codes2688 Sparsebeta1betaPlan141.d2688
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan141.ok2688

theorem row1230 : (packedStencil 3 1230).NamedBank := by
  have cert := CompactRows.cover3_1230
  exact SparsePlan.bank_fixed cert 193 (by decide +kernel) (by decide +kernel)

def codes : List ℕ := [2490,1032,2328,870,384,5118,3660,4632,3174,1716,2688,1230]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row2490
  · exact row1032
  · exact row2328
  · exact row870
  · exact row384
  · exact row5118
  · exact row3660
  · exact row4632
  · exact row3174
  · exact row1716
  · exact row2688
  · exact row1230

end Seven.GateCore.beta1betaCompactBank22
