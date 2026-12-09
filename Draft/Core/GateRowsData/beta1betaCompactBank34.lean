module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan114
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan175
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan204
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan23
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan281
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan284
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan51
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan98
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read1
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read1
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank34

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2332 : (packedStencil 3 2332).NamedBank := by
  have cert := CompactRows.cover3_2332
  have equal : beta1betaModes.m2332.bad = Sparsebeta1betaPlan114.bad2332 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan114.codes2332 Sparsebeta1betaPlan114.d2332
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan114.ok2332

theorem row874 : (packedStencil 3 874).NamedBank := by
  have cert := CompactRows.cover3_874
  have equal : beta1betaModes.m874.bad = Sparsebeta1betaPlan51.bad874 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan51.codes874 Sparsebeta1betaPlan51.d874
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan51.ok874

theorem row388 : (packedStencil 3 388).NamedBank := by
  have cert := CompactRows.cover3_388
  have equal : beta1betaModes.m388.bad = Sparsebeta1betaPlan23.bad388 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan23.codes388 Sparsebeta1betaPlan23.d388
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan23.ok388

theorem row226 : (packedStencil 3 226).NamedBank := by
  have cert := CompactRows.cover3_226
  exact SparsePlan.bank_fixed cert 169 (by decide +kernel) (by decide +kernel)

theorem row4636 : (packedStencil 3 4636).NamedBank := by
  have cert := CompactRows.cover3_4636
  have equal : beta1betaModes.m4636.bad = Sparsebeta1betaPlan284.bad4636 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan284.codes4636 Sparsebeta1betaPlan284.d4636
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan284.ok4636

theorem row3178 : (packedStencil 3 3178).NamedBank := by
  have cert := CompactRows.cover3_3178
  have equal : beta1betaModes.m3178.bad = Sparsebeta1betaPlan204.bad3178 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan204.codes3178 Sparsebeta1betaPlan204.d3178
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan204.ok3178

theorem row1720 : (packedStencil 3 1720).NamedBank := by
  have cert := CompactRows.cover3_1720
  have equal : beta1betaModes.m1720.bad = Sparsebeta1betaPlan98.bad1720 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan98.codes1720 Sparsebeta1betaPlan98.d1720
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan98.ok1720

theorem row2692 : (packedStencil 3 2692).NamedBank := by
  have cert := CompactRows.cover3_2692
  exact SparsePlan.bank_fixed cert 193 (by decide +kernel) (by decide +kernel)

theorem row1234 : (packedStencil 3 1234).NamedBank := by
  have cert := CompactRows.cover3_1234
  exact SparsePlan.bank_fixed cert 203 (by decide +kernel) (by decide +kernel)

theorem row4474 : (packedStencil 3 4474).NamedBank := by
  have cert := CompactRows.cover3_4474
  have equal : beta1betaModes.m4474.bad = Sparsebeta1betaPlan281.bad4474 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan281.codes4474 Sparsebeta1betaPlan281.d4474
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan281.ok4474

theorem row3016 : (packedStencil 3 3016).NamedBank := by
  have cert := CompactRows.cover3_3016
  have equal : beta1betaModes.m3016.bad = Sparsebeta1betaPlan175.bad3016 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan175.codes3016 Sparsebeta1betaPlan175.d3016
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan175.ok3016

theorem row1558 : (packedStencil 3 1558).NamedBank := by
  have cert := CompactRows.cover3_1558
  exact SparsePlan.bank_fixed cert 45 (by decide +kernel) (by decide +kernel)

def codes : List ℕ := [2332,874,388,226,4636,3178,1720,2692,1234,4474,3016,1558]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row2332
  · exact row874
  · exact row388
  · exact row226
  · exact row4636
  · exact row3178
  · exact row1720
  · exact row2692
  · exact row1234
  · exact row4474
  · exact row3016
  · exact row1558

end Seven.GateCore.beta1betaCompactBank34
