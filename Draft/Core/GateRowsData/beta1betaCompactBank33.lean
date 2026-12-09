module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan115
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan118
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan129
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan166
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan32
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan44
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan53
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan55
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan70
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan94
public import Draft.Core.GateRowsData.beta1betaClass1522S1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read1
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank33

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2548 : (packedStencil 3 2548).NamedBank := by
  have cert := CompactRows.cover3_2548
  have equal : beta1betaModes.m2548.bad = Sparsebeta1betaPlan129.bad2548 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan129.codes2548 Sparsebeta1betaPlan129.d2548
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan129.ok2548

theorem row1090 : (packedStencil 3 1090).NamedBank := by
  have cert := CompactRows.cover3_1090
  have equal : beta1betaModes.m1090.bad = Sparsebeta1betaPlan70.bad1090 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan70.codes1090 Sparsebeta1betaPlan70.d1090
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan70.ok1090

theorem row604 : (packedStencil 3 604).NamedBank := by
  have cert := CompactRows.cover3_604
  have equal : beta1betaModes.m604.bad = Sparsebeta1betaPlan44.bad604 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan44.codes604 Sparsebeta1betaPlan44.d604
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan44.ok604

theorem row2386 : (packedStencil 3 2386).NamedBank := by
  have cert := CompactRows.cover3_2386
  have equal : beta1betaModes.m2386.bad = Sparsebeta1betaPlan115.bad2386 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan115.codes2386 Sparsebeta1betaPlan115.d2386
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan115.ok2386

theorem row928 : (packedStencil 3 928).NamedBank := by
  have cert := CompactRows.cover3_928
  have equal : beta1betaModes.m928.bad = Sparsebeta1betaPlan53.bad928 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan53.codes928 Sparsebeta1betaPlan53.d928
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan53.ok928

theorem row442 : (packedStencil 3 442).NamedBank := by
  have cert := CompactRows.cover3_442
  have equal : beta1betaModes.m442.bad = Sparsebeta1betaPlan32.bad442 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan32.codes442 Sparsebeta1betaPlan32.d442
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan32.ok442

theorem row4438 : (packedStencil 3 4438).NamedBank := by
  have cert := CompactRows.cover3_4438
  exact SparsePlan.bank_fixed cert 227 (by decide +kernel) (by decide +kernel)

theorem row2980 : (packedStencil 3 2980).NamedBank := by
  have cert := CompactRows.cover3_2980
  have equal : beta1betaModes.m2980.bad = Sparsebeta1betaPlan166.bad2980 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan166.codes2980 Sparsebeta1betaPlan166.d2980
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan166.ok2980

theorem row1522 : (packedStencil 3 1522).NamedBank := by
  have cert := CompactRows.cover3_1522
  let rare : List ℕ := [1,17,33,49]
  have select : ∀ z : Fin (2^(packedStencil 3 1522).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 3 1522).kinds z.val.testBit ∉ rare := by decide +kernel
  have ordinary : SparsePlan.regularWords (packedStencil 3 1522).kinds rare beta1betaModes.m1522.bad =
      Sparsebeta1betaPlan94.bad1522 := by decide +kernel
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which | which | which
    · apply beta1betaClass1522S1.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass1522S1.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass1522S1.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass1522S1.extension
      rw [which]
      decide +kernel
  · exact ByClass.single (SparsePlan.regular_request Sparsebeta1betaPlan94.codes1522 Sparsebeta1betaPlan94.d1522
      (by decide +kernel) (by decide +kernel) ordinary Sparsebeta1betaPlan94.ok1522 (select z difficult))

theorem row2494 : (packedStencil 3 2494).NamedBank := by
  have cert := CompactRows.cover3_2494
  have equal : beta1betaModes.m2494.bad = Sparsebeta1betaPlan118.bad2494 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan118.codes2494 Sparsebeta1betaPlan118.d2494
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan118.ok2494

theorem row1036 : (packedStencil 3 1036).NamedBank := by
  have cert := CompactRows.cover3_1036
  have equal : beta1betaModes.m1036.bad = Sparsebeta1betaPlan55.bad1036 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan55.codes1036 Sparsebeta1betaPlan55.d1036
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan55.ok1036

theorem row550 : (packedStencil 3 550).NamedBank := by
  have cert := CompactRows.cover3_550
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

def codes : List ℕ := [2548,1090,604,2386,928,442,4438,2980,1522,2494,1036,550]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row2548
  · exact row1090
  · exact row604
  · exact row2386
  · exact row928
  · exact row442
  · exact row4438
  · exact row2980
  · exact row1522
  · exact row2494
  · exact row1036
  · exact row550

end Seven.GateCore.beta1betaCompactBank33
