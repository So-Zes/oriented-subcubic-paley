module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan164
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan20
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan200
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan283
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan29
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan55
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan97
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read1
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

namespace Seven.GateCore.beta1betaCompactBank52

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row434 : (packedStencil 3 434).NamedBank := by
  have cert := CompactRows.cover3_434
  have equal : beta1betaModes.m434.bad = Sparsebeta1betaPlan29.bad434 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan29.codes434 Sparsebeta1betaPlan29.d434
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan29.ok434

theorem row2972 : (packedStencil 3 2972).NamedBank := by
  have cert := CompactRows.cover3_2972
  have equal : beta1betaModes.m2972.bad = Sparsebeta1betaPlan164.bad2972 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan164.codes2972 Sparsebeta1betaPlan164.d2972
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan164.ok2972

theorem row2486 : (packedStencil 3 2486).NamedBank := by
  have cert := CompactRows.cover3_2486
  exact SparsePlan.bank_fixed cert 227 (by decide +kernel) (by decide +kernel)

theorem row1028 : (packedStencil 3 1028).NamedBank := by
  have cert := CompactRows.cover3_1028
  have equal : beta1betaModes.m1028.bad = Sparsebeta1betaPlan55.bad1028 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan55.codes1028 Sparsebeta1betaPlan55.d1028
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan55.ok1028

theorem row2324 : (packedStencil 3 2324).NamedBank := by
  have cert := CompactRows.cover3_2324
  exact SparsePlan.bank_fixed cert 227 (by decide +kernel) (by decide +kernel)

theorem row866 : (packedStencil 3 866).NamedBank := by
  have cert := CompactRows.cover3_866
  exact SparsePlan.bank_fixed cert 101 (by decide +kernel) (by decide +kernel)

theorem row380 : (packedStencil 3 380).NamedBank := by
  have cert := CompactRows.cover3_380
  have equal : beta1betaModes.m380.bad = Sparsebeta1betaPlan20.bad380 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan20.codes380 Sparsebeta1betaPlan20.d380
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan20.ok380

theorem row4628 : (packedStencil 3 4628).NamedBank := by
  have cert := CompactRows.cover3_4628
  have equal : beta1betaModes.m4628.bad = Sparsebeta1betaPlan283.bad4628 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan283.codes4628 Sparsebeta1betaPlan283.d4628
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan283.ok4628

theorem row3170 : (packedStencil 3 3170).NamedBank := by
  have cert := CompactRows.cover3_3170
  have equal : beta1betaModes.m3170.bad = Sparsebeta1betaPlan200.bad3170 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan200.codes3170 Sparsebeta1betaPlan200.d3170
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan200.ok3170

theorem row1712 : (packedStencil 3 1712).NamedBank := by
  have cert := CompactRows.cover3_1712
  have equal : beta1betaModes.m1712.bad = Sparsebeta1betaPlan97.bad1712 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan97.codes1712 Sparsebeta1betaPlan97.d1712
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan97.ok1712

theorem row2684 : (packedStencil 3 2684).NamedBank := by
  have cert := CompactRows.cover3_2684
  exact SparsePlan.bank_fixed cert 193 (by decide +kernel) (by decide +kernel)

theorem row1226 : (packedStencil 3 1226).NamedBank := by
  have cert := CompactRows.cover3_1226
  exact SparsePlan.bank_fixed cert 193 (by decide +kernel) (by decide +kernel)

def codes : List ℕ := [434,2972,2486,1028,2324,866,380,4628,3170,1712,2684,1226]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row434
  · exact row2972
  · exact row2486
  · exact row1028
  · exact row2324
  · exact row866
  · exact row380
  · exact row4628
  · exact row3170
  · exact row1712
  · exact row2684
  · exact row1226

end Seven.GateCore.beta1betaCompactBank52
