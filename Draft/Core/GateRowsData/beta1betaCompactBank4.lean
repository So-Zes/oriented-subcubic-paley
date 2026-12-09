module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan106
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan128
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan140
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan148
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan195
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan227
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan291
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan69
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan82
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan92
public import Draft.Core.GateRowsData.beta1betaClass1332S80
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read4
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank4

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2547 : (packedStencil 3 2547).NamedBank := by
  have cert := CompactRows.cover3_2547
  have equal : beta1betaModes.m2547.bad = Sparsebeta1betaPlan128.bad2547 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan128.codes2547 Sparsebeta1betaPlan128.d2547
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan128.ok2547

theorem row4734 : (packedStencil 3 4734).NamedBank := by
  have cert := CompactRows.cover3_4734
  have equal : beta1betaModes.m4734.bad = Sparsebeta1betaPlan291.bad4734 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan291.codes4734 Sparsebeta1betaPlan291.d4734
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan291.ok4734

theorem row1089 : (packedStencil 3 1089).NamedBank := by
  have cert := CompactRows.cover3_1089
  have equal : beta1betaModes.m1089.bad = Sparsebeta1betaPlan69.bad1089 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan69.codes1089 Sparsebeta1betaPlan69.d1089
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan69.ok1089

theorem row3276 : (packedStencil 3 3276).NamedBank := by
  have cert := CompactRows.cover3_3276
  have equal : beta1betaModes.m3276.bad = Sparsebeta1betaPlan227.bad3276 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan227.codes3276 Sparsebeta1betaPlan227.d3276
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan227.ok3276

theorem row1818 : (packedStencil 3 1818).NamedBank := by
  have cert := CompactRows.cover3_1818
  have equal : beta1betaModes.m1818.bad = Sparsebeta1betaPlan106.bad1818 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan106.codes1818 Sparsebeta1betaPlan106.d1818
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan106.ok1818

theorem row2790 : (packedStencil 3 2790).NamedBank := by
  have cert := CompactRows.cover3_2790
  have equal : beta1betaModes.m2790.bad = Sparsebeta1betaPlan148.bad2790 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan148.codes2790 Sparsebeta1betaPlan148.d2790
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan148.ok2790

theorem row1332 : (packedStencil 3 1332).NamedBank := by
  have cert := CompactRows.cover3_1332
  let rare : List ℕ := [80,112]
  have select : ∀ z : Fin (2^(packedStencil 3 1332).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 3 1332).kinds z.val.testBit ∉ rare := by decide +kernel
  have ordinary : SparsePlan.regularWords (packedStencil 3 1332).kinds rare beta1betaModes.m1332.bad =
      Sparsebeta1betaPlan92.bad1332 := by decide +kernel
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which
    · apply beta1betaClass1332S80.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass1332S80.extension
      rw [which]
      decide +kernel
  · exact ByClass.single (SparsePlan.regular_request Sparsebeta1betaPlan92.codes1332 Sparsebeta1betaPlan92.d1332
      (by decide +kernel) (by decide +kernel) ordinary Sparsebeta1betaPlan92.ok1332 (select z difficult))

theorem row4572 : (packedStencil 3 4572).NamedBank := by
  have cert := CompactRows.cover3_4572
  exact SparsePlan.bank_fixed cert 227 (by decide +kernel) (by decide +kernel)

theorem row3114 : (packedStencil 3 3114).NamedBank := by
  have cert := CompactRows.cover3_3114
  have equal : beta1betaModes.m3114.bad = Sparsebeta1betaPlan195.bad3114 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan195.codes3114 Sparsebeta1betaPlan195.d3114
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan195.ok3114

theorem row1656 : (packedStencil 3 1656).NamedBank := by
  have cert := CompactRows.cover3_1656
  exact SparsePlan.bank_fixed cert 45 (by decide +kernel) (by decide +kernel)

theorem row2628 : (packedStencil 3 2628).NamedBank := by
  have cert := CompactRows.cover3_2628
  have equal : beta1betaModes.m2628.bad = Sparsebeta1betaPlan140.bad2628 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan140.codes2628 Sparsebeta1betaPlan140.d2628
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan140.ok2628

theorem row1170 : (packedStencil 3 1170).NamedBank := by
  have cert := CompactRows.cover3_1170
  have equal : beta1betaModes.m1170.bad = Sparsebeta1betaPlan82.bad1170 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan82.codes1170 Sparsebeta1betaPlan82.d1170
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan82.ok1170

def codes : List ℕ := [2547,4734,1089,3276,1818,2790,1332,4572,3114,1656,2628,1170]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row2547
  · exact row4734
  · exact row1089
  · exact row3276
  · exact row1818
  · exact row2790
  · exact row1332
  · exact row4572
  · exact row3114
  · exact row1656
  · exact row2628
  · exact row1170

end Seven.GateCore.beta1betaCompactBank4
