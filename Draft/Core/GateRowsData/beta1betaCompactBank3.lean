module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading3
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan108
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan210
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan231
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan239
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan262
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan273
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan293
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan295
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan314
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan325
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read4
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank3

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row4788 : (packedStencil 3 4788).NamedBank := by
  have cert := CompactRows.cover3_4788
  have equal : beta1betaModes.m4788.bad = Sparsebeta1betaPlan293.bad4788 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan293.codes4788 Sparsebeta1betaPlan293.d4788
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan293.ok4788

theorem row3330 : (packedStencil 3 3330).NamedBank := by
  have cert := CompactRows.cover3_3330
  have equal : beta1betaModes.m3330.bad = Sparsebeta1betaPlan231.bad3330 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan231.codes3330 Sparsebeta1betaPlan231.d3330
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan231.ok3330

theorem row1872 : (packedStencil 3 1872).NamedBank := by
  have cert := CompactRows.cover3_1872
  have equal : beta1betaModes.m1872.bad = Sparsebeta1betaPlan108.bad1872 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan108.codes1872 Sparsebeta1betaPlan108.d1872
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan108.ok1872

theorem row3195 : (packedStencil 3 3195).NamedBank := by
  have cert := CompactRows.cover3_3195
  have equal : beta1betaModes.m3195.bad = Sparsebeta1betaPlan210.bad3195 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan210.codes3195 Sparsebeta1betaPlan210.d3195
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan210.ok3195

theorem row5382 : (packedStencil 3 5382).NamedBank := by
  have cert := CompactRows.cover3_5382
  have equal : beta1betaModes.m5382.bad = Sparsebeta1betaPlan325.bad5382 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan325.codes5382 Sparsebeta1betaPlan325.d5382
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan325.ok5382

theorem row3924 : (packedStencil 3 3924).NamedBank := by
  have cert := CompactRows.cover3_3924
  have equal : beta1betaModes.m3924.bad = Sparsebeta1betaPlan273.bad3924 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan273.codes3924 Sparsebeta1betaPlan273.d3924
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan273.ok3924

theorem row4896 : (packedStencil 3 4896).NamedBank := by
  have cert := CompactRows.cover3_4896
  have equal : beta1betaModes.m4896.bad = Sparsebeta1betaPlan295.bad4896 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan295.codes4896 Sparsebeta1betaPlan295.d4896
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan295.ok4896

theorem row3438 : (packedStencil 3 3438).NamedBank := by
  have cert := CompactRows.cover3_3438
  have equal : beta1betaModes.m3438.bad = Sparsebeta1betaPlan239.bad3438 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan239.codes3438 Sparsebeta1betaPlan239.d3438
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan239.ok3438

theorem row1980 : (packedStencil 3 1980).NamedBank := by
  have cert := CompactRows.cover3_1980
  exact SparsePlan.bank_fixed cert 161 (by decide +kernel) (by decide +kernel)

theorem row3033 : (packedStencil 3 3033).NamedBank := by
  have cert := CompactRows.cover3_3033
  exact SparsePlan.bank_fixed cert 9 (by decide +kernel) (by decide +kernel)

theorem row5220 : (packedStencil 3 5220).NamedBank := by
  have cert := CompactRows.cover3_5220
  have equal : beta1betaModes.m5220.bad = Sparsebeta1betaPlan314.bad5220 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan314.codes5220 Sparsebeta1betaPlan314.d5220
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan314.ok5220

theorem row3762 : (packedStencil 3 3762).NamedBank := by
  have cert := CompactRows.cover3_3762
  have equal : beta1betaModes.m3762.bad = Sparsebeta1betaPlan262.bad3762 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan262.codes3762 Sparsebeta1betaPlan262.d3762
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan262.ok3762

def codes : List ℕ := [4788,3330,1872,3195,5382,3924,4896,3438,1980,3033,5220,3762]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row4788
  · exact row3330
  · exact row1872
  · exact row3195
  · exact row5382
  · exact row3924
  · exact row4896
  · exact row3438
  · exact row1980
  · exact row3033
  · exact row5220
  · exact row3762

end Seven.GateCore.beta1betaCompactBank3
