module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan121
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan173
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan26
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan281
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan38
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan5
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan60
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan95
public import Draft.Core.GateRowsData.beta1betaClass418S16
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

namespace Seven.GateCore.beta1betaCompactBank42

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row4468 : (packedStencil 3 4468).NamedBank := by
  have cert := CompactRows.cover3_4468
  have equal : beta1betaModes.m4468.bad = Sparsebeta1betaPlan281.bad4468 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan281.codes4468 Sparsebeta1betaPlan281.d4468
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan281.ok4468

theorem row823 : (packedStencil 3 823).NamedBank := by
  have cert := CompactRows.cover3_823
  exact SparsePlan.bank_fixed cert 161 (by decide +kernel) (by decide +kernel)

theorem row3010 : (packedStencil 3 3010).NamedBank := by
  have cert := CompactRows.cover3_3010
  have equal : beta1betaModes.m3010.bad = Sparsebeta1betaPlan173.bad3010 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan173.codes3010 Sparsebeta1betaPlan173.d3010
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan173.ok3010

theorem row1552 : (packedStencil 3 1552).NamedBank := by
  have cert := CompactRows.cover3_1552
  have equal : beta1betaModes.m1552.bad = Sparsebeta1betaPlan95.bad1552 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan95.codes1552 Sparsebeta1betaPlan95.d1552
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan95.ok1552

theorem row337 : (packedStencil 3 337).NamedBank := by
  have cert := CompactRows.cover3_337
  have equal : beta1betaModes.m337.bad = Sparsebeta1betaPlan5.bad337 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan5.codes337 Sparsebeta1betaPlan5.d337
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan5.ok337

theorem row2524 : (packedStencil 3 2524).NamedBank := by
  have cert := CompactRows.cover3_2524
  have equal : beta1betaModes.m2524.bad = Sparsebeta1betaPlan121.bad2524 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan121.codes2524 Sparsebeta1betaPlan121.d2524
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan121.ok2524

theorem row1066 : (packedStencil 3 1066).NamedBank := by
  have cert := CompactRows.cover3_1066
  have equal : beta1betaModes.m1066.bad = Sparsebeta1betaPlan60.bad1066 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan60.codes1066 Sparsebeta1betaPlan60.d1066
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan60.ok1066

theorem row580 : (packedStencil 3 580).NamedBank := by
  have cert := CompactRows.cover3_580
  have equal : beta1betaModes.m580.bad = Sparsebeta1betaPlan38.bad580 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan38.codes580 Sparsebeta1betaPlan38.d580
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan38.ok580

theorem row2362 : (packedStencil 3 2362).NamedBank := by
  have cert := CompactRows.cover3_2362
  exact SparsePlan.bank_fixed cert 203 (by decide +kernel) (by decide +kernel)

theorem row904 : (packedStencil 3 904).NamedBank := by
  have cert := CompactRows.cover3_904
  exact SparsePlan.bank_fixed cert 203 (by decide +kernel) (by decide +kernel)

theorem row418 : (packedStencil 3 418).NamedBank := by
  have cert := CompactRows.cover3_418
  let rare : List ℕ := [16,48]
  have select : ∀ z : Fin (2^(packedStencil 3 418).ports.length), z.val ∉ rare →
      SparsePlan.key (packedStencil 3 418).kinds z.val.testBit ∉ rare := by decide +kernel
  have ordinary : SparsePlan.regularWords (packedStencil 3 418).kinds rare beta1betaModes.m418.bad =
      Sparsebeta1betaPlan26.bad418 := by decide +kernel
  apply Stencil.bank_of_classes cert
  intro z
  by_cases difficult : z.val ∈ rare
  · simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at difficult
    rcases difficult with which | which
    · apply beta1betaClass418S16.extension
      rw [which]
      decide +kernel
    · apply beta1betaClass418S16.extension
      rw [which]
      decide +kernel
  · exact ByClass.single (SparsePlan.regular_request Sparsebeta1betaPlan26.codes418 Sparsebeta1betaPlan26.d418
      (by decide +kernel) (by decide +kernel) ordinary Sparsebeta1betaPlan26.ok418 (select z difficult))

theorem row2227 : (packedStencil 3 2227).NamedBank := by
  have cert := CompactRows.cover3_2227
  exact SparsePlan.bank_fixed cert 195 (by decide +kernel) (by decide +kernel)

def codes : List ℕ := [4468,823,3010,1552,337,2524,1066,580,2362,904,418,2227]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row4468
  · exact row823
  · exact row3010
  · exact row1552
  · exact row337
  · exact row2524
  · exact row1066
  · exact row580
  · exact row2362
  · exact row904
  · exact row418
  · exact row2227

end Seven.GateCore.beta1betaCompactBank42
