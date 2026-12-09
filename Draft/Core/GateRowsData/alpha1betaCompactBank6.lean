module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.AlphaScalarReading0
public import Draft.Core.GateRowsData.AlphaScalarReading1
public import Draft.Core.GateRowsData.AlphaScalarReading2
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan18
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan22
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan31
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan35
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan4
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan42
public import Draft.Core.GateRowsData.alpha1betaClass1333S15
public import Draft.Core.GateRowsData.alpha1betaClass1333S16
public import Draft.Core.GateRowsData.alpha1betaClass1333S17
public import Draft.Core.GateRowsData.alpha1betaClass1333S20
public import Draft.Core.GateRowsData.alpha1betaModesPart2
public import Draft.Core.GateRowsData.alpha1betaModesPart3
public import Draft.Core.GateRowsData.alpha1betaTransportLevel1Read0
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateFlatDecide
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.alpha1betaCompactBank6

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1819 : (packedStencil 1 1819).NamedBank := by
  have cert := CompactRows.cover1_1819
  have equal : alpha1betaModes.m1819.bad = Sparsealpha1betaPlan42.bad1819 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan42.codes1819 Sparsealpha1betaPlan42.d1819
    (by flat_decide) (by flat_decide) Sparsealpha1betaPlan42.ok1819

theorem row1333 : (packedStencil 1 1333).NamedBank := by
  have cert := CompactRows.cover1_1333
  let rare : List ℕ := [15,16,17,20,47,48,49,52]
  have select : ∀ z : Fin (2^(packedStencil 1 1333).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 1 1333).kinds z.val.testBit ∉ rare := by flat_decide
  have ordinary : SparsePlan.regularWords (packedStencil 1 1333).kinds rare alpha1betaModes.m1333.bad =
      Sparsealpha1betaPlan31.bad1333 := by flat_decide
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which | which | which | which | which
    · apply alpha1betaClass1333S15.extension
      rw [which]
      flat_decide
    · apply alpha1betaClass1333S16.extension
      rw [which]
      flat_decide
    · apply alpha1betaClass1333S17.extension
      rw [which]
      flat_decide
    · apply alpha1betaClass1333S20.extension
      rw [which]
      flat_decide
    · apply alpha1betaClass1333S15.extension
      rw [which]
      flat_decide
    · apply alpha1betaClass1333S16.extension
      rw [which]
      flat_decide
    · apply alpha1betaClass1333S17.extension
      rw [which]
      flat_decide
    · apply alpha1betaClass1333S20.extension
      rw [which]
      flat_decide
  · exact ByClass.single (SparsePlan.regular_request Sparsealpha1betaPlan31.codes1333 Sparsealpha1betaPlan31.d1333
      (by flat_decide) (by flat_decide) ordinary Sparsealpha1betaPlan31.ok1333 (select z difficult))

theorem row928 : (packedStencil 1 928).NamedBank := by
  have cert := CompactRows.cover1_928
  exact Stencil.NamedBank.empty cert

theorem row442 : (packedStencil 1 442).NamedBank := by
  have cert := CompactRows.cover1_442
  exact Stencil.NamedBank.empty cert

theorem row1603 : (packedStencil 1 1603).NamedBank := by
  have cert := CompactRows.cover1_1603
  have equal : alpha1betaModes.m1603.bad = Sparsealpha1betaPlan35.bad1603 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan35.codes1603 Sparsealpha1betaPlan35.d1603
    (by flat_decide) (by flat_decide) Sparsealpha1betaPlan35.ok1603

theorem row1117 : (packedStencil 1 1117).NamedBank := by
  have cert := CompactRows.cover1_1117
  have equal : alpha1betaModes.m1117.bad = Sparsealpha1betaPlan22.bad1117 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan22.codes1117 Sparsealpha1betaPlan22.d1117
    (by flat_decide) (by flat_decide) Sparsealpha1betaPlan22.ok1117

theorem row631 : (packedStencil 1 631).NamedBank := by
  have cert := CompactRows.cover1_631
  have equal : alpha1betaModes.m631.bad = Sparsealpha1betaPlan4.bad631 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan4.codes631 Sparsealpha1betaPlan4.d631
    (by flat_decide) (by flat_decide) Sparsealpha1betaPlan4.ok631

theorem row226 : (packedStencil 1 226).NamedBank := by
  have cert := CompactRows.cover1_226
  exact Stencil.NamedBank.empty cert

theorem row910 : (packedStencil 1 910).NamedBank := by
  have cert := CompactRows.cover1_910
  exact Stencil.NamedBank.empty cert

theorem row424 : (packedStencil 1 424).NamedBank := by
  have cert := CompactRows.cover1_424
  exact Stencil.NamedBank.empty cert

theorem row1585 : (packedStencil 1 1585).NamedBank := by
  have cert := CompactRows.cover1_1585
  have equal : alpha1betaModes.m1585.bad = Sparsealpha1betaPlan35.bad1585 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan35.codes1585 Sparsealpha1betaPlan35.d1585
    (by flat_decide) (by flat_decide) Sparsealpha1betaPlan35.ok1585

theorem row1099 : (packedStencil 1 1099).NamedBank := by
  have cert := CompactRows.cover1_1099
  have equal : alpha1betaModes.m1099.bad = Sparsealpha1betaPlan18.bad1099 := by flat_decide
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan18.codes1099 Sparsealpha1betaPlan18.d1099
    (by flat_decide) (by flat_decide) Sparsealpha1betaPlan18.ok1099

def codes : List ℕ := [1819,1333,928,442,1603,1117,631,226,910,424,1585,1099]

theorem covered : ∀ w ∈ codes, (packedStencil 1 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1819
  · exact row1333
  · exact row928
  · exact row442
  · exact row1603
  · exact row1117
  · exact row631
  · exact row226
  · exact row910
  · exact row424
  · exact row1585
  · exact row1099

end Seven.GateCore.alpha1betaCompactBank6
