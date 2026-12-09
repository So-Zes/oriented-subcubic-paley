module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan133
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan186
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan201
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan321
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan35
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan47
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan74
public import Draft.Core.GateRowsData.beta1betaModesPart1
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

namespace Seven.GateCore.beta1betaCompactBank12

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1272 : (packedStencil 3 1272).NamedBank := by
  have cert := CompactRows.cover3_1272
  exact SparsePlan.bank_fixed cert 193 (by decide +kernel) (by decide +kernel)

theorem row4512 : (packedStencil 3 4512).NamedBank := by
  have cert := CompactRows.cover3_4512
  exact SparsePlan.bank_fixed cert 161 (by decide +kernel) (by decide +kernel)

theorem row3054 : (packedStencil 3 3054).NamedBank := by
  have cert := CompactRows.cover3_3054
  have equal : beta1betaModes.m3054.bad = Sparsebeta1betaPlan186.bad3054 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan186.codes3054 Sparsebeta1betaPlan186.d3054
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan186.ok3054

theorem row1596 : (packedStencil 3 1596).NamedBank := by
  have cert := CompactRows.cover3_1596
  exact SparsePlan.bank_fixed cert 161 (by decide +kernel) (by decide +kernel)

theorem row2568 : (packedStencil 3 2568).NamedBank := by
  have cert := CompactRows.cover3_2568
  have equal : beta1betaModes.m2568.bad = Sparsebeta1betaPlan133.bad2568 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan133.codes2568 Sparsebeta1betaPlan133.d2568
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan133.ok2568

theorem row1110 : (packedStencil 3 1110).NamedBank := by
  have cert := CompactRows.cover3_1110
  have equal : beta1betaModes.m1110.bad = Sparsebeta1betaPlan74.bad1110 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan74.codes1110 Sparsebeta1betaPlan74.d1110
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan74.ok1110

theorem row624 : (packedStencil 3 624).NamedBank := by
  have cert := CompactRows.cover3_624
  have equal : beta1betaModes.m624.bad = Sparsebeta1betaPlan47.bad624 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan47.codes624 Sparsebeta1betaPlan47.d624
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan47.ok624

theorem row2406 : (packedStencil 3 2406).NamedBank := by
  have cert := CompactRows.cover3_2406
  exact SparsePlan.bank_fixed cert 11 (by decide +kernel) (by decide +kernel)

theorem row948 : (packedStencil 3 948).NamedBank := by
  have cert := CompactRows.cover3_948
  exact SparsePlan.bank_fixed cert 11 (by decide +kernel) (by decide +kernel)

theorem row462 : (packedStencil 3 462).NamedBank := by
  have cert := CompactRows.cover3_462
  have equal : beta1betaModes.m462.bad = Sparsebeta1betaPlan35.bad462 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan35.codes462 Sparsebeta1betaPlan35.d462
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan35.ok462

theorem row3171 : (packedStencil 3 3171).NamedBank := by
  have cert := CompactRows.cover3_3171
  have equal : beta1betaModes.m3171.bad = Sparsebeta1betaPlan201.bad3171 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan201.codes3171 Sparsebeta1betaPlan201.d3171
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan201.ok3171

theorem row5358 : (packedStencil 3 5358).NamedBank := by
  have cert := CompactRows.cover3_5358
  have equal : beta1betaModes.m5358.bad = Sparsebeta1betaPlan321.bad5358 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan321.codes5358 Sparsebeta1betaPlan321.d5358
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan321.ok5358

def codes : List ℕ := [1272,4512,3054,1596,2568,1110,624,2406,948,462,3171,5358]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1272
  · exact row4512
  · exact row3054
  · exact row1596
  · exact row2568
  · exact row1110
  · exact row624
  · exact row2406
  · exact row948
  · exact row462
  · exact row3171
  · exact row5358

end Seven.GateCore.beta1betaCompactBank12
