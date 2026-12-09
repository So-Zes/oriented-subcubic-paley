module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan114
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan118
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan165
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan21
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan30
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan51
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan52
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan55
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan94
public import Draft.Core.GateRowsData.beta1betaClass436S29
public import Draft.Core.GateRowsData.beta1betaClass436S93
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read1
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank40

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2380 : (packedStencil 3 2380).NamedBank := by
  have cert := CompactRows.cover3_2380
  exact SparsePlan.bank_fixed cert 11 (by decide +kernel) (by decide +kernel)

theorem row922 : (packedStencil 3 922).NamedBank := by
  have cert := CompactRows.cover3_922
  have equal : beta1betaModes.m922.bad = Sparsebeta1betaPlan52.bad922 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan52.codes922 Sparsebeta1betaPlan52.d922
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan52.ok922

theorem row436 : (packedStencil 3 436).NamedBank := by
  have cert := CompactRows.cover3_436
  let rare : List ℕ := [29,61,93,125]
  have select : ∀ z : Fin (2^(packedStencil 3 436).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 3 436).kinds z.val.testBit ∉ rare := by decide +kernel
  have ordinary : SparsePlan.regularWords (packedStencil 3 436).kinds rare beta1betaModes.m436.bad =
      Sparsebeta1betaPlan30.bad436 := by decide +kernel
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which
    · apply beta1betaClass436S29.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass436S29.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass436S93.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass436S93.extension
      rw [which]
      decide +kernel
  · exact ByClass.single (SparsePlan.regular_request Sparsebeta1betaPlan30.codes436 Sparsebeta1betaPlan30.d436
      (by decide +kernel) (by decide +kernel) ordinary Sparsebeta1betaPlan30.ok436 (select z difficult))

theorem row4432 : (packedStencil 3 4432).NamedBank := by
  have cert := CompactRows.cover3_4432
  exact SparsePlan.bank_fixed cert 227 (by decide +kernel) (by decide +kernel)

theorem row2974 : (packedStencil 3 2974).NamedBank := by
  have cert := CompactRows.cover3_2974
  have equal : beta1betaModes.m2974.bad = Sparsebeta1betaPlan165.bad2974 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan165.codes2974 Sparsebeta1betaPlan165.d2974
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan165.ok2974

theorem row1516 : (packedStencil 3 1516).NamedBank := by
  have cert := CompactRows.cover3_1516
  have equal : beta1betaModes.m1516.bad = Sparsebeta1betaPlan94.bad1516 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan94.codes1516 Sparsebeta1betaPlan94.d1516
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan94.ok1516

theorem row2488 : (packedStencil 3 2488).NamedBank := by
  have cert := CompactRows.cover3_2488
  have equal : beta1betaModes.m2488.bad = Sparsebeta1betaPlan118.bad2488 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan118.codes2488 Sparsebeta1betaPlan118.d2488
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan118.ok2488

theorem row1030 : (packedStencil 3 1030).NamedBank := by
  have cert := CompactRows.cover3_1030
  have equal : beta1betaModes.m1030.bad = Sparsebeta1betaPlan55.bad1030 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan55.codes1030 Sparsebeta1betaPlan55.d1030
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan55.ok1030

theorem row544 : (packedStencil 3 544).NamedBank := by
  have cert := CompactRows.cover3_544
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

theorem row2326 : (packedStencil 3 2326).NamedBank := by
  have cert := CompactRows.cover3_2326
  have equal : beta1betaModes.m2326.bad = Sparsebeta1betaPlan114.bad2326 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan114.codes2326 Sparsebeta1betaPlan114.d2326
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan114.ok2326

theorem row868 : (packedStencil 3 868).NamedBank := by
  have cert := CompactRows.cover3_868
  have equal : beta1betaModes.m868.bad = Sparsebeta1betaPlan51.bad868 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan51.codes868 Sparsebeta1betaPlan51.d868
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan51.ok868

theorem row382 : (packedStencil 3 382).NamedBank := by
  have cert := CompactRows.cover3_382
  have equal : beta1betaModes.m382.bad = Sparsebeta1betaPlan21.bad382 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan21.codes382 Sparsebeta1betaPlan21.d382
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan21.ok382

def codes : List ℕ := [2380,922,436,4432,2974,1516,2488,1030,544,2326,868,382]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row2380
  · exact row922
  · exact row436
  · exact row4432
  · exact row2974
  · exact row1516
  · exact row2488
  · exact row1030
  · exact row544
  · exact row2326
  · exact row868
  · exact row382

end Seven.GateCore.beta1betaCompactBank40
