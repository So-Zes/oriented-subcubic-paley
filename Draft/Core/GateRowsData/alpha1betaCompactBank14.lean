module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.AlphaScalarReading0
public import Draft.Core.GateRowsData.AlphaScalarReading1
public import Draft.Core.GateRowsData.AlphaScalarReading2
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan1
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan11
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan2
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan5
public import Draft.Core.GateRowsData.alpha1betaClass599S16
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateRowsData.alpha1betaTransportLevel1Read0
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.alpha1betaCompactBank14

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row389 : (packedStencil 1 389).NamedBank := by
  have cert := CompactRows.cover1_389
  exact SparsePlan.bank_fixed cert 67 (by decide +kernel) (by decide +kernel)

theorem row857 : (packedStencil 1 857).NamedBank := by
  have cert := CompactRows.cover1_857
  have equal : alpha1betaModes.m857.bad = Sparsealpha1betaPlan5.bad857 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan5.codes857 Sparsealpha1betaPlan5.d857
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan5.ok857

theorem row371 : (packedStencil 1 371).NamedBank := by
  have cert := CompactRows.cover1_371
  have equal : alpha1betaModes.m371.bad = Sparsealpha1betaPlan1.bad371 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan1.codes371 Sparsealpha1betaPlan1.d371
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan1.ok371

theorem row1787 : (packedStencil 1 1787).NamedBank := by
  have cert := CompactRows.cover1_1787
  exact SparsePlan.bank_fixed cert 67 (by decide +kernel) (by decide +kernel)

theorem row1301 : (packedStencil 1 1301).NamedBank := by
  have cert := CompactRows.cover1_1301
  exact SparsePlan.bank_fixed cert 67 (by decide +kernel) (by decide +kernel)

theorem row896 : (packedStencil 1 896).NamedBank := by
  have cert := CompactRows.cover1_896
  exact Stencil.NamedBank.empty cert

theorem row410 : (packedStencil 1 410).NamedBank := by
  have cert := CompactRows.cover1_410
  exact Stencil.NamedBank.empty cert

theorem row1571 : (packedStencil 1 1571).NamedBank := by
  have cert := CompactRows.cover1_1571
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

theorem row1085 : (packedStencil 1 1085).NamedBank := by
  have cert := CompactRows.cover1_1085
  have equal : alpha1betaModes.m1085.bad = Sparsealpha1betaPlan11.bad1085 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan11.codes1085 Sparsealpha1betaPlan11.d1085
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan11.ok1085

theorem row599 : (packedStencil 1 599).NamedBank := by
  have cert := CompactRows.cover1_599
  let rare : List ℕ := [16,18,48,50]
  have select : ∀ z : Fin (2^(packedStencil 1 599).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 1 599).kinds z.val.testBit ∉ rare := by decide +kernel
  have ordinary : SparsePlan.regularWords (packedStencil 1 599).kinds rare alpha1betaModes.m599.bad =
      Sparsealpha1betaPlan2.bad599 := by decide +kernel
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which
    · apply alpha1betaClass599S16.extension
      rw [which]
      decide +kernel
    · apply alpha1betaClass599S16.extension
      rw [which]
      decide +kernel
    · apply alpha1betaClass599S16.extension
      rw [which]
      decide +kernel
    · apply alpha1betaClass599S16.extension
      rw [which]
      decide +kernel
  · exact ByClass.single (SparsePlan.regular_request Sparsealpha1betaPlan2.codes599 Sparsealpha1betaPlan2.d599
      (by decide +kernel) (by decide +kernel) ordinary Sparsealpha1betaPlan2.ok599 (select z difficult))

theorem row194 : (packedStencil 1 194).NamedBank := by
  have cert := CompactRows.cover1_194
  exact Stencil.NamedBank.empty cert

theorem row788 : (packedStencil 1 788).NamedBank := by
  have cert := CompactRows.cover1_788
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [389,857,371,1787,1301,896,410,1571,1085,599,194,788]

theorem covered : ∀ w ∈ codes, (packedStencil 1 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row389
  · exact row857
  · exact row371
  · exact row1787
  · exact row1301
  · exact row896
  · exact row410
  · exact row1571
  · exact row1085
  · exact row599
  · exact row194
  · exact row788

end Seven.GateCore.alpha1betaCompactBank14
