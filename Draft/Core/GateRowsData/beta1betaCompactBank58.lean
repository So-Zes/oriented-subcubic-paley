module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan111
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan112
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan116
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan151
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan279
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan48
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan50
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan53
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan6
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan93
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read1
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read1
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank58

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row4388 : (packedStencil 3 4388).NamedBank := by
  have cert := CompactRows.cover3_4388
  have equal : beta1betaModes.m4388.bad = Sparsebeta1betaPlan279.bad4388 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan279.codes4388 Sparsebeta1betaPlan279.d4388
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan279.ok4388

theorem row2930 : (packedStencil 3 2930).NamedBank := by
  have cert := CompactRows.cover3_2930
  have equal : beta1betaModes.m2930.bad = Sparsebeta1betaPlan151.bad2930 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan151.codes2930 Sparsebeta1betaPlan151.d2930
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan151.ok2930

theorem row1472 : (packedStencil 3 1472).NamedBank := by
  have cert := CompactRows.cover3_1472
  have equal : beta1betaModes.m1472.bad = Sparsebeta1betaPlan93.bad1472 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan93.codes1472 Sparsebeta1betaPlan93.d1472
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan93.ok1472

theorem row2444 : (packedStencil 3 2444).NamedBank := by
  have cert := CompactRows.cover3_2444
  have equal : beta1betaModes.m2444.bad = Sparsebeta1betaPlan116.bad2444 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan116.codes2444 Sparsebeta1betaPlan116.d2444
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan116.ok2444

theorem row986 : (packedStencil 3 986).NamedBank := by
  have cert := CompactRows.cover3_986
  have equal : beta1betaModes.m986.bad = Sparsebeta1betaPlan53.bad986 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan53.codes986 Sparsebeta1betaPlan53.d986
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan53.ok986

theorem row500 : (packedStencil 3 500).NamedBank := by
  have cert := CompactRows.cover3_500
  exact SparsePlan.bank_fixed cert 225 (by decide +kernel) (by decide +kernel)

theorem row2282 : (packedStencil 3 2282).NamedBank := by
  have cert := CompactRows.cover3_2282
  have equal : beta1betaModes.m2282.bad = Sparsebeta1betaPlan112.bad2282 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan112.codes2282 Sparsebeta1betaPlan112.d2282
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan112.ok2282

theorem row824 : (packedStencil 3 824).NamedBank := by
  have cert := CompactRows.cover3_824
  have equal : beta1betaModes.m824.bad = Sparsebeta1betaPlan50.bad824 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan50.codes824 Sparsebeta1betaPlan50.d824
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan50.ok824

theorem row338 : (packedStencil 3 338).NamedBank := by
  have cert := CompactRows.cover3_338
  have equal : beta1betaModes.m338.bad = Sparsebeta1betaPlan6.bad338 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan6.codes338 Sparsebeta1betaPlan6.d338
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan6.ok338

theorem row176 : (packedStencil 3 176).NamedBank := by
  have cert := CompactRows.cover3_176
  exact SparsePlan.bank_fixed cert 101 (by decide +kernel) (by decide +kernel)

theorem row2228 : (packedStencil 3 2228).NamedBank := by
  have cert := CompactRows.cover3_2228
  have equal : beta1betaModes.m2228.bad = Sparsebeta1betaPlan111.bad2228 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan111.codes2228 Sparsebeta1betaPlan111.d2228
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan111.ok2228

theorem row770 : (packedStencil 3 770).NamedBank := by
  have cert := CompactRows.cover3_770
  have equal : beta1betaModes.m770.bad = Sparsebeta1betaPlan48.bad770 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan48.codes770 Sparsebeta1betaPlan48.d770
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan48.ok770

def codes : List ℕ := [4388,2930,1472,2444,986,500,2282,824,338,176,2228,770]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row4388
  · exact row2930
  · exact row1472
  · exact row2444
  · exact row986
  · exact row500
  · exact row2282
  · exact row824
  · exact row338
  · exact row176
  · exact row2228
  · exact row770

end Seven.GateCore.beta1betaCompactBank58
