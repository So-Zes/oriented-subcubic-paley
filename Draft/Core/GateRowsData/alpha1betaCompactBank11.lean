module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.AlphaScalarReading0
public import Draft.Core.GateRowsData.AlphaScalarReading1
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan12
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan2
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan5
public import Draft.Core.GateRowsData.Sparsealpha1betaPlan8
public import Draft.Core.GateRowsData.alpha1betaClass583S16
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaTransportLevel1Read0
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.alpha1betaCompactBank11

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1087 : (packedStencil 1 1087).NamedBank := by
  have cert := CompactRows.cover1_1087
  have equal : alpha1betaModes.m1087.bad = Sparsealpha1betaPlan12.bad1087 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan12.codes1087 Sparsealpha1betaPlan12.d1087
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan12.ok1087

theorem row601 : (packedStencil 1 601).NamedBank := by
  have cert := CompactRows.cover1_601
  exact SparsePlan.bank_fixed cert 101 (by decide +kernel) (by decide +kernel)

theorem row196 : (packedStencil 1 196).NamedBank := by
  have cert := CompactRows.cover1_196
  exact Stencil.NamedBank.empty cert

theorem row871 : (packedStencil 1 871).NamedBank := by
  have cert := CompactRows.cover1_871
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

theorem row385 : (packedStencil 1 385).NamedBank := by
  have cert := CompactRows.cover1_385
  exact SparsePlan.bank_fixed cert 15 (by decide +kernel) (by decide +kernel)

theorem row1555 : (packedStencil 1 1555).NamedBank := by
  have cert := CompactRows.cover1_1555
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

theorem row1069 : (packedStencil 1 1069).NamedBank := by
  have cert := CompactRows.cover1_1069
  have equal : alpha1betaModes.m1069.bad = Sparsealpha1betaPlan8.bad1069 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan8.codes1069 Sparsealpha1betaPlan8.d1069
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan8.ok1069

theorem row583 : (packedStencil 1 583).NamedBank := by
  have cert := CompactRows.cover1_583
  let rare : List ℕ := [16,20,48,52]
  have select : ∀ z : Fin (2^(packedStencil 1 583).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 1 583).kinds z.val.testBit ∉ rare := by decide +kernel
  have ordinary : SparsePlan.regularWords (packedStencil 1 583).kinds rare alpha1betaModes.m583.bad =
      Sparsealpha1betaPlan2.bad583 := by decide +kernel
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which
    · apply alpha1betaClass583S16.extension
      rw [which]
      decide +kernel
    · apply alpha1betaClass583S16.extension
      rw [which]
      decide +kernel
    · apply alpha1betaClass583S16.extension
      rw [which]
      decide +kernel
    · apply alpha1betaClass583S16.extension
      rw [which]
      decide +kernel
  · exact ByClass.single (SparsePlan.regular_request Sparsealpha1betaPlan2.codes583 Sparsealpha1betaPlan2.d583
      (by decide +kernel) (by decide +kernel) ordinary Sparsealpha1betaPlan2.ok583 (select z difficult))

theorem row178 : (packedStencil 1 178).NamedBank := by
  have cert := CompactRows.cover1_178
  exact Stencil.NamedBank.empty cert

theorem row772 : (packedStencil 1 772).NamedBank := by
  have cert := CompactRows.cover1_772
  exact Stencil.NamedBank.empty cert

theorem row286 : (packedStencil 1 286).NamedBank := by
  have cert := CompactRows.cover1_286
  exact Stencil.NamedBank.empty cert

theorem row853 : (packedStencil 1 853).NamedBank := by
  have cert := CompactRows.cover1_853
  have equal : alpha1betaModes.m853.bad = Sparsealpha1betaPlan5.bad853 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsealpha1betaPlan5.codes853 Sparsealpha1betaPlan5.d853
    (by decide +kernel) (by decide +kernel) Sparsealpha1betaPlan5.ok853

def codes : List ℕ := [1087,601,196,871,385,1555,1069,583,178,772,286,853]

theorem covered : ∀ w ∈ codes, (packedStencil 1 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1087
  · exact row601
  · exact row196
  · exact row871
  · exact row385
  · exact row1555
  · exact row1069
  · exact row583
  · exact row178
  · exact row772
  · exact row286
  · exact row853

end Seven.GateCore.alpha1betaCompactBank11
