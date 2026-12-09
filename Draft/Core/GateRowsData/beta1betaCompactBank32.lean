module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan13
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan142
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan182
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan211
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan282
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan284
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan54
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan84
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan96
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan99
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read1
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read4
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read0
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank32

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row4654 : (packedStencil 3 4654).NamedBank := by
  have cert := CompactRows.cover3_4654
  have equal : beta1betaModes.m4654.bad = Sparsebeta1betaPlan284.bad4654 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan284.codes4654 Sparsebeta1betaPlan284.d4654
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan284.ok4654

theorem row1009 : (packedStencil 3 1009).NamedBank := by
  have cert := CompactRows.cover3_1009
  have equal : beta1betaModes.m1009.bad = Sparsebeta1betaPlan54.bad1009 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan54.codes1009 Sparsebeta1betaPlan54.d1009
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan54.ok1009

theorem row3196 : (packedStencil 3 3196).NamedBank := by
  have cert := CompactRows.cover3_3196
  have equal : beta1betaModes.m3196.bad = Sparsebeta1betaPlan211.bad3196 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan211.codes3196 Sparsebeta1betaPlan211.d3196
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan211.ok3196

theorem row1738 : (packedStencil 3 1738).NamedBank := by
  have cert := CompactRows.cover3_1738
  have equal : beta1betaModes.m1738.bad = Sparsebeta1betaPlan99.bad1738 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan99.codes1738 Sparsebeta1betaPlan99.d1738
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan99.ok1738

theorem row2710 : (packedStencil 3 2710).NamedBank := by
  have cert := CompactRows.cover3_2710
  have equal : beta1betaModes.m2710.bad = Sparsebeta1betaPlan142.bad2710 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan142.codes2710 Sparsebeta1betaPlan142.d2710
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan142.ok2710

theorem row1252 : (packedStencil 3 1252).NamedBank := by
  have cert := CompactRows.cover3_1252
  have equal : beta1betaModes.m1252.bad = Sparsebeta1betaPlan84.bad1252 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan84.codes1252 Sparsebeta1betaPlan84.d1252
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan84.ok1252

theorem row2305 : (packedStencil 3 2305).NamedBank := by
  have cert := CompactRows.cover3_2305
  exact Stencil.NamedBank.empty cert

theorem row4492 : (packedStencil 3 4492).NamedBank := by
  have cert := CompactRows.cover3_4492
  have equal : beta1betaModes.m4492.bad = Sparsebeta1betaPlan282.bad4492 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan282.codes4492 Sparsebeta1betaPlan282.d4492
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan282.ok4492

theorem row847 : (packedStencil 3 847).NamedBank := by
  have cert := CompactRows.cover3_847
  exact Stencil.NamedBank.empty cert

theorem row3034 : (packedStencil 3 3034).NamedBank := by
  have cert := CompactRows.cover3_3034
  have equal : beta1betaModes.m3034.bad = Sparsebeta1betaPlan182.bad3034 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan182.codes3034 Sparsebeta1betaPlan182.d3034
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan182.ok3034

theorem row1576 : (packedStencil 3 1576).NamedBank := by
  have cert := CompactRows.cover3_1576
  have equal : beta1betaModes.m1576.bad = Sparsebeta1betaPlan96.bad1576 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan96.codes1576 Sparsebeta1betaPlan96.d1576
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan96.ok1576

theorem row361 : (packedStencil 3 361).NamedBank := by
  have cert := CompactRows.cover3_361
  have equal : beta1betaModes.m361.bad = Sparsebeta1betaPlan13.bad361 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan13.codes361 Sparsebeta1betaPlan13.d361
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan13.ok361

def codes : List ℕ := [4654,1009,3196,1738,2710,1252,2305,4492,847,3034,1576,361]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row4654
  · exact row1009
  · exact row3196
  · exact row1738
  · exact row2710
  · exact row1252
  · exact row2305
  · exact row4492
  · exact row847
  · exact row3034
  · exact row1576
  · exact row361

end Seven.GateCore.beta1betaCompactBank32
