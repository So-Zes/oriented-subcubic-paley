module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan10
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan113
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan216
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan278
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan330
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan54
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read1
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read4
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read0
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank25

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2454 : (packedStencil 3 2454).NamedBank := by
  have cert := CompactRows.cover3_2454
  exact SparsePlan.bank_fixed cert 193 (by decide +kernel) (by decide +kernel)

theorem row996 : (packedStencil 3 996).NamedBank := by
  have cert := CompactRows.cover3_996
  have equal : beta1betaModes.m996.bad = Sparsebeta1betaPlan54.bad996 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan54.codes996 Sparsebeta1betaPlan54.d996
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan54.ok996

theorem row2292 : (packedStencil 3 2292).NamedBank := by
  have cert := CompactRows.cover3_2292
  have equal : beta1betaModes.m2292.bad = Sparsebeta1betaPlan113.bad2292 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan113.codes2292 Sparsebeta1betaPlan113.d2292
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan113.ok2292

theorem row834 : (packedStencil 3 834).NamedBank := by
  have cert := CompactRows.cover3_834
  exact SparsePlan.bank_fixed cert 47 (by decide +kernel) (by decide +kernel)

theorem row348 : (packedStencil 3 348).NamedBank := by
  have cert := CompactRows.cover3_348
  have equal : beta1betaModes.m348.bad = Sparsebeta1betaPlan10.bad348 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan10.codes348 Sparsebeta1betaPlan10.d348
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan10.ok348

theorem row2238 : (packedStencil 3 2238).NamedBank := by
  have cert := CompactRows.cover3_2238
  exact Stencil.NamedBank.empty cert

theorem row780 : (packedStencil 3 780).NamedBank := by
  have cert := CompactRows.cover3_780
  exact SparsePlan.bank_fixed cert 71 (by decide +kernel) (by decide +kernel)

theorem row294 : (packedStencil 3 294).NamedBank := by
  have cert := CompactRows.cover3_294
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

theorem row132 : (packedStencil 3 132).NamedBank := by
  have cert := CompactRows.cover3_132
  exact SparsePlan.bank_fixed cert 101 (by decide +kernel) (by decide +kernel)

theorem row5590 : (packedStencil 3 5590).NamedBank := by
  have cert := CompactRows.cover3_5590
  have equal : beta1betaModes.m5590.bad = Sparsebeta1betaPlan330.bad5590 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan330.codes5590 Sparsebeta1betaPlan330.d5590
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan330.ok5590

theorem row4132 : (packedStencil 3 4132).NamedBank := by
  have cert := CompactRows.cover3_4132
  have equal : beta1betaModes.m4132.bad = Sparsebeta1betaPlan278.bad4132 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan278.codes4132 Sparsebeta1betaPlan278.d4132
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan278.ok4132

theorem row3241 : (packedStencil 3 3241).NamedBank := by
  have cert := CompactRows.cover3_3241
  have equal : beta1betaModes.m3241.bad = Sparsebeta1betaPlan216.bad3241 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan216.codes3241 Sparsebeta1betaPlan216.d3241
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan216.ok3241

def codes : List ℕ := [2454,996,2292,834,348,2238,780,294,132,5590,4132,3241]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row2454
  · exact row996
  · exact row2292
  · exact row834
  · exact row348
  · exact row2238
  · exact row780
  · exact row294
  · exact row132
  · exact row5590
  · exact row4132
  · exact row3241

end Seven.GateCore.beta1betaCompactBank25
