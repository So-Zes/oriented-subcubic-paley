module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan116
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan131
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan168
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan51
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan53
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan56
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan72
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read1
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read4
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank8

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1584 : (packedStencil 3 1584).NamedBank := by
  have cert := CompactRows.cover3_1584
  exact SparsePlan.bank_fixed cert 45 (by decide +kernel) (by decide +kernel)

theorem row2556 : (packedStencil 3 2556).NamedBank := by
  have cert := CompactRows.cover3_2556
  have equal : beta1betaModes.m2556.bad = Sparsebeta1betaPlan131.bad2556 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan131.codes2556 Sparsebeta1betaPlan131.d2556
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan131.ok2556

theorem row1098 : (packedStencil 3 1098).NamedBank := by
  have cert := CompactRows.cover3_1098
  have equal : beta1betaModes.m1098.bad = Sparsebeta1betaPlan72.bad1098 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan72.codes1098 Sparsebeta1betaPlan72.d1098
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan72.ok1098

theorem row2394 : (packedStencil 3 2394).NamedBank := by
  have cert := CompactRows.cover3_2394
  have equal : beta1betaModes.m2394.bad = Sparsebeta1betaPlan116.bad2394 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan116.codes2394 Sparsebeta1betaPlan116.d2394
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan116.ok2394

theorem row936 : (packedStencil 3 936).NamedBank := by
  have cert := CompactRows.cover3_936
  have equal : beta1betaModes.m936.bad = Sparsebeta1betaPlan53.bad936 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan53.codes936 Sparsebeta1betaPlan53.d936
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan53.ok936

theorem row2988 : (packedStencil 3 2988).NamedBank := by
  have cert := CompactRows.cover3_2988
  have equal : beta1betaModes.m2988.bad = Sparsebeta1betaPlan168.bad2988 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan168.codes2988 Sparsebeta1betaPlan168.d2988
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan168.ok2988

theorem row2502 : (packedStencil 3 2502).NamedBank := by
  have cert := CompactRows.cover3_2502
  exact Stencil.NamedBank.empty cert

theorem row1044 : (packedStencil 3 1044).NamedBank := by
  have cert := CompactRows.cover3_1044
  have equal : beta1betaModes.m1044.bad = Sparsebeta1betaPlan56.bad1044 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan56.codes1044 Sparsebeta1betaPlan56.d1044
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan56.ok1044

theorem row2340 : (packedStencil 3 2340).NamedBank := by
  have cert := CompactRows.cover3_2340
  exact SparsePlan.bank_fixed cert 169 (by decide +kernel) (by decide +kernel)

theorem row882 : (packedStencil 3 882).NamedBank := by
  have cert := CompactRows.cover3_882
  have equal : beta1betaModes.m882.bad = Sparsebeta1betaPlan51.bad882 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan51.codes882 Sparsebeta1betaPlan51.d882
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan51.ok882

theorem row5592 : (packedStencil 3 5592).NamedBank := by
  have cert := CompactRows.cover3_5592
  exact Stencil.NamedBank.empty cert

theorem row4134 : (packedStencil 3 4134).NamedBank := by
  have cert := CompactRows.cover3_4134
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [1584,2556,1098,2394,936,2988,2502,1044,2340,882,5592,4134]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1584
  · exact row2556
  · exact row1098
  · exact row2394
  · exact row936
  · exact row2988
  · exact row2502
  · exact row1044
  · exact row2340
  · exact row882
  · exact row5592
  · exact row4134

end Seven.GateCore.beta1betaCompactBank8
