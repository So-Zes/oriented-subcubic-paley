module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan128
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan181
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan31
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan43
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan68
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read1
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read1
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank21

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1734 : (packedStencil 3 1734).NamedBank := by
  have cert := CompactRows.cover3_1734
  exact SparsePlan.bank_fixed cert 45 (by decide +kernel) (by decide +kernel)

theorem row2706 : (packedStencil 3 2706).NamedBank := by
  have cert := CompactRows.cover3_2706
  exact SparsePlan.bank_fixed cert 193 (by decide +kernel) (by decide +kernel)

theorem row1248 : (packedStencil 3 1248).NamedBank := by
  have cert := CompactRows.cover3_1248
  exact SparsePlan.bank_fixed cert 203 (by decide +kernel) (by decide +kernel)

theorem row4488 : (packedStencil 3 4488).NamedBank := by
  have cert := CompactRows.cover3_4488
  exact SparsePlan.bank_fixed cert 227 (by decide +kernel) (by decide +kernel)

theorem row3030 : (packedStencil 3 3030).NamedBank := by
  have cert := CompactRows.cover3_3030
  have equal : beta1betaModes.m3030.bad = Sparsebeta1betaPlan181.bad3030 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan181.codes3030 Sparsebeta1betaPlan181.d3030
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan181.ok3030

theorem row1572 : (packedStencil 3 1572).NamedBank := by
  have cert := CompactRows.cover3_1572
  exact SparsePlan.bank_fixed cert 161 (by decide +kernel) (by decide +kernel)

theorem row2544 : (packedStencil 3 2544).NamedBank := by
  have cert := CompactRows.cover3_2544
  have equal : beta1betaModes.m2544.bad = Sparsebeta1betaPlan128.bad2544 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan128.codes2544 Sparsebeta1betaPlan128.d2544
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan128.ok2544

theorem row1086 : (packedStencil 3 1086).NamedBank := by
  have cert := CompactRows.cover3_1086
  have equal : beta1betaModes.m1086.bad = Sparsebeta1betaPlan68.bad1086 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan68.codes1086 Sparsebeta1betaPlan68.d1086
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan68.ok1086

theorem row600 : (packedStencil 3 600).NamedBank := by
  have cert := CompactRows.cover3_600
  have equal : beta1betaModes.m600.bad = Sparsebeta1betaPlan43.bad600 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan43.codes600 Sparsebeta1betaPlan43.d600
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan43.ok600

theorem row2382 : (packedStencil 3 2382).NamedBank := by
  have cert := CompactRows.cover3_2382
  exact SparsePlan.bank_fixed cert 161 (by decide +kernel) (by decide +kernel)

theorem row924 : (packedStencil 3 924).NamedBank := by
  have cert := CompactRows.cover3_924
  exact Stencil.NamedBank.empty cert

theorem row438 : (packedStencil 3 438).NamedBank := by
  have cert := CompactRows.cover3_438
  have equal : beta1betaModes.m438.bad = Sparsebeta1betaPlan31.bad438 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan31.codes438 Sparsebeta1betaPlan31.d438
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan31.ok438

def codes : List ℕ := [1734,2706,1248,4488,3030,1572,2544,1086,600,2382,924,438]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1734
  · exact row2706
  · exact row1248
  · exact row4488
  · exact row3030
  · exact row1572
  · exact row2544
  · exact row1086
  · exact row600
  · exact row2382
  · exact row924
  · exact row438

end Seven.GateCore.beta1betaCompactBank21
