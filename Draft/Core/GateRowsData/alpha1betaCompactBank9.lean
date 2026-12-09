module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.AlphaScalarReading0
public import Draft.Core.GateRowsData.AlphaScalarReading1
public import Draft.Core.GateRowsData.PublishedTetraForks
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan1
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan16
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan2
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan3
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan35
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan5
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan9
public import Draft.Core.GateRowsData.alpha1betaClass1093S177
public import Draft.Core.GateRowsData.alpha1betaClass1093S240
public import Draft.Core.GateRowsData.alpha1betaClass1093S66
public import Draft.Core.GateRowsData.alpha1betaClass607S36
public import Draft.Core.GateRowsData.alpha1betaClass607S4
public import Draft.Core.GateRowsData.alpha1betaClass607S40
public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
public import Draft.Core.GateFlatDecide
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.alpha1betaCompactBank9

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1579 : (packedStencil 1 1579).NamedBank := by
  have cert := CompactRows.cover1_1579
  have equal : alpha1betaModes.m1579.bad = Sparsealpha1betaPlan35.bad1579 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan35.codes1579 Sparsealpha1betaPlan35.d1579
    (by flat_decide) (by flat_decide) Sparsealpha1betaPlan35.ok1579

theorem row364 : (packedStencil 1 364).NamedBank := by
  have cert := CompactRows.cover1_364
  have equal : alpha1betaModes.m364.bad = Sparsealpha1betaPlan1.bad364 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan1.codes364 Sparsealpha1betaPlan1.d364
    (by flat_decide) (by flat_decide) Sparsealpha1betaPlan1.ok364

theorem row1093 : (packedStencil 1 1093).NamedBank := by
  have cert := CompactRows.cover1_1093
  let rare : List ℕ := [66,177,240]
  have select : ∀ z : Fin (2^(packedStencil 1 1093).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 1 1093).kinds z.val.testBit ∉ rare := by flat_decide
  have ordinary : SparsePlan.regularWords (packedStencil 1 1093).kinds rare alpha1betaModes.m1093.bad =
      Sparsealpha1betaPlan16.bad1093 := by flat_decide
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which
    · apply alpha1betaClass1093S66.extension
      rw [which]
      flat_decide
    · apply alpha1betaClass1093S177.extension
      rw [which]
      flat_decide
    · apply alpha1betaClass1093S240.extension
      rw [which]
      flat_decide
  · exact ByClass.single (SparsePlan.regular_request Sparsealpha1betaPlan16.codes1093 Sparsealpha1betaPlan16.d1093
      (by flat_decide) (by flat_decide) ordinary Sparsealpha1betaPlan16.ok1093 (select z difficult))

theorem row607 : (packedStencil 1 607).NamedBank := by
  have cert := CompactRows.cover1_607
  let rare : List ℕ := [4,36,40,68,100,104]
  have select : ∀ z : Fin (2^(packedStencil 1 607).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 1 607).kinds z.val.testBit ∉ rare := by flat_decide
  have ordinary : SparsePlan.regularWords (packedStencil 1 607).kinds rare alpha1betaModes.m607.bad =
      Sparsealpha1betaPlan3.bad607 := by flat_decide
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which | which | which
    · apply alpha1betaClass607S4.extension
      rw [which]
      flat_decide
    · apply alpha1betaClass607S36.extension
      rw [which]
      flat_decide
    · apply alpha1betaClass607S40.extension
      rw [which]
      flat_decide
    · apply alpha1betaClass607S4.extension
      rw [which]
      flat_decide
    · apply alpha1betaClass607S36.extension
      rw [which]
      flat_decide
    · apply alpha1betaClass607S40.extension
      rw [which]
      flat_decide
  · exact ByClass.single (SparsePlan.regular_request Sparsealpha1betaPlan3.codes607 Sparsealpha1betaPlan3.d607
      (by flat_decide) (by flat_decide) ordinary Sparsealpha1betaPlan3.ok607 (select z difficult))

theorem row202 : (packedStencil 1 202).NamedBank :=
  PublishedTetraForks.alpha

theorem row796 : (packedStencil 1 796).NamedBank := by
  have cert := CompactRows.cover1_796
  exact Stencil.NamedBank.empty cert

theorem row310 : (packedStencil 1 310).NamedBank := by
  have cert := CompactRows.cover1_310
  exact Stencil.NamedBank.empty cert

theorem row877 : (packedStencil 1 877).NamedBank := by
  have cert := CompactRows.cover1_877
  have equal : alpha1betaModes.m877.bad = Sparsealpha1betaPlan5.bad877 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan5.codes877 Sparsealpha1betaPlan5.d877
    (by flat_decide) (by flat_decide) Sparsealpha1betaPlan5.ok877

theorem row391 : (packedStencil 1 391).NamedBank := by
  have cert := CompactRows.cover1_391
  have equal : alpha1betaModes.m391.bad = Sparsealpha1betaPlan2.bad391 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan2.codes391 Sparsealpha1betaPlan2.d391
    (by flat_decide) (by flat_decide) Sparsealpha1betaPlan2.ok391

theorem row1561 : (packedStencil 1 1561).NamedBank := by
  have cert := CompactRows.cover1_1561
  exact SparsePlan.bank_fixed cert 225 (by flat_decide) (by flat_decide)

theorem row1075 : (packedStencil 1 1075).NamedBank := by
  have cert := CompactRows.cover1_1075
  have equal : alpha1betaModes.m1075.bad = Sparsealpha1betaPlan9.bad1075 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan9.codes1075 Sparsealpha1betaPlan9.d1075
    (by flat_decide) (by flat_decide) Sparsealpha1betaPlan9.ok1075

theorem row589 : (packedStencil 1 589).NamedBank := by
  have cert := CompactRows.cover1_589
  exact SparsePlan.bank_fixed cert 13 (by flat_decide) (by flat_decide)

def codes : List ℕ := [1579,364,1093,607,202,796,310,877,391,1561,1075,589]

theorem covered : ∀ w ∈ codes, (packedStencil 1 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1579
  · exact row364
  · exact row1093
  · exact row607
  · exact row202
  · exact row796
  · exact row310
  · exact row877
  · exact row391
  · exact row1561
  · exact row1075
  · exact row589

end Seven.GateCore.alpha1betaCompactBank9
