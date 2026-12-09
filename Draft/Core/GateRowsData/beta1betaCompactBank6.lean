module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.BetaScalarReading3
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan103
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan145
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan223
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan236
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan260
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan270
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan288
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan312
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan322
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan53
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan89
public import Draft.Core.GateRowsData.beta1betaClass3258S40
public import Draft.Core.GateRowsData.beta1betaClass3258S41
public import Draft.Core.GateRowsData.beta1betaClass3258S42
public import Draft.Core.GateRowsData.beta1betaClass3258S43
public import Draft.Core.GateRowsData.beta1betaClass5364S19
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

namespace Seven.GateCore.beta1betaCompactBank6

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2412 : (packedStencil 3 2412).NamedBank := by
  have cert := CompactRows.cover3_2412
  exact SparsePlan.bank_fixed cert 135 (by decide +kernel) (by decide +kernel)

theorem row954 : (packedStencil 3 954).NamedBank := by
  have cert := CompactRows.cover3_954
  have equal : beta1betaModes.m954.bad = Sparsebeta1betaPlan53.bad954 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan53.codes954 Sparsebeta1betaPlan53.d954
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan53.ok954

theorem row5364 : (packedStencil 3 5364).NamedBank := by
  have cert := CompactRows.cover3_5364
  let rare : List ℕ := [19,23,51,55]
  have select : ∀ z : Fin (2^(packedStencil 3 5364).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 3 5364).kinds z.val.testBit ∉ rare := by decide +kernel
  have ordinary : SparsePlan.regularWords (packedStencil 3 5364).kinds rare beta1betaModes.m5364.bad =
      Sparsebeta1betaPlan322.bad5364 := by decide +kernel
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which
    · apply beta1betaClass5364S19.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass5364S19.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass5364S19.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass5364S19.extension
      rw [which]
      decide +kernel
  · exact ByClass.single (SparsePlan.regular_request Sparsebeta1betaPlan322.codes5364 Sparsebeta1betaPlan322.d5364
      (by decide +kernel) (by decide +kernel) ordinary Sparsebeta1betaPlan322.ok5364 (select z difficult))

theorem row3906 : (packedStencil 3 3906).NamedBank := by
  have cert := CompactRows.cover3_3906
  have equal : beta1betaModes.m3906.bad = Sparsebeta1betaPlan270.bad3906 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan270.codes3906 Sparsebeta1betaPlan270.d3906
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan270.ok3906

theorem row3420 : (packedStencil 3 3420).NamedBank := by
  have cert := CompactRows.cover3_3420
  have equal : beta1betaModes.m3420.bad = Sparsebeta1betaPlan236.bad3420 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan236.codes3420 Sparsebeta1betaPlan236.d3420
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan236.ok3420

theorem row5202 : (packedStencil 3 5202).NamedBank := by
  have cert := CompactRows.cover3_5202
  have equal : beta1betaModes.m5202.bad = Sparsebeta1betaPlan312.bad5202 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan312.codes5202 Sparsebeta1betaPlan312.d5202
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan312.ok5202

theorem row3744 : (packedStencil 3 3744).NamedBank := by
  have cert := CompactRows.cover3_3744
  have equal : beta1betaModes.m3744.bad = Sparsebeta1betaPlan260.bad3744 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan260.codes3744 Sparsebeta1betaPlan260.d3744
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan260.ok3744

theorem row4716 : (packedStencil 3 4716).NamedBank := by
  have cert := CompactRows.cover3_4716
  have equal : beta1betaModes.m4716.bad = Sparsebeta1betaPlan288.bad4716 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan288.codes4716 Sparsebeta1betaPlan288.d4716
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan288.ok4716

theorem row3258 : (packedStencil 3 3258).NamedBank := by
  have cert := CompactRows.cover3_3258
  let rare : List ℕ := [40,41,42,43,44,45,46,47]
  have select : ∀ z : Fin (2^(packedStencil 3 3258).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 3 3258).kinds z.val.testBit ∉ rare := by decide +kernel
  have ordinary : SparsePlan.regularWords (packedStencil 3 3258).kinds rare beta1betaModes.m3258.bad =
      Sparsebeta1betaPlan223.bad3258 := by decide +kernel
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which | which | which | which | which
    · apply beta1betaClass3258S40.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass3258S41.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass3258S42.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass3258S43.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass3258S40.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass3258S41.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass3258S42.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass3258S43.extension
      rw [which]
      decide +kernel
  · exact ByClass.single (SparsePlan.regular_request Sparsebeta1betaPlan223.codes3258 Sparsebeta1betaPlan223.d3258
      (by decide +kernel) (by decide +kernel) ordinary Sparsebeta1betaPlan223.ok3258 (select z difficult))

theorem row1800 : (packedStencil 3 1800).NamedBank := by
  have cert := CompactRows.cover3_1800
  have equal : beta1betaModes.m1800.bad = Sparsebeta1betaPlan103.bad1800 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan103.codes1800 Sparsebeta1betaPlan103.d1800
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan103.ok1800

theorem row2772 : (packedStencil 3 2772).NamedBank := by
  have cert := CompactRows.cover3_2772
  have equal : beta1betaModes.m2772.bad = Sparsebeta1betaPlan145.bad2772 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan145.codes2772 Sparsebeta1betaPlan145.d2772
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan145.ok2772

theorem row1314 : (packedStencil 3 1314).NamedBank := by
  have cert := CompactRows.cover3_1314
  have equal : beta1betaModes.m1314.bad = Sparsebeta1betaPlan89.bad1314 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan89.codes1314 Sparsebeta1betaPlan89.d1314
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan89.ok1314

def codes : List ℕ := [2412,954,5364,3906,3420,5202,3744,4716,3258,1800,2772,1314]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row2412
  · exact row954
  · exact row5364
  · exact row3906
  · exact row3420
  · exact row5202
  · exact row3744
  · exact row4716
  · exact row3258
  · exact row1800
  · exact row2772
  · exact row1314

end Seven.GateCore.beta1betaCompactBank6
