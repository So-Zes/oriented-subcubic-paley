module

public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.BetaScalarReading0
public import Draft.Core.GateRowsData.BetaScalarReading1
public import Draft.Core.GateRowsData.BetaScalarReading2
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan115
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan119
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan158
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan171
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan25
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan37
public import Draft.Core.GateRowsData.Sparsebeta1betaPlan59
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read0
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read1
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read2
public import Draft.Core.GateRowsData.beta1betaTransportLevel1Read3
public import Draft.Core.GateRowsData.beta1betaTransportLevel2Read1
public import Draft.Core.GateSinglePlan
public import Draft.Core.GateSparseChart
public import Draft.Core.GateSparsePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.beta1betaCompactBank53

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row4466 : (packedStencil 3 4466).NamedBank := by
  have cert := CompactRows.cover3_4466
  exact SparsePlan.bank_fixed cert 101 (by decide +kernel) (by decide +kernel)

theorem row3008 : (packedStencil 3 3008).NamedBank := by
  have cert := CompactRows.cover3_3008
  have equal : beta1betaModes.m3008.bad = Sparsebeta1betaPlan171.bad3008 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan171.codes3008 Sparsebeta1betaPlan171.d3008
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan171.ok3008

theorem row1550 : (packedStencil 3 1550).NamedBank := by
  have cert := CompactRows.cover3_1550
  exact SparsePlan.bank_fixed cert 45 (by decide +kernel) (by decide +kernel)

theorem row2522 : (packedStencil 3 2522).NamedBank := by
  have cert := CompactRows.cover3_2522
  have equal : beta1betaModes.m2522.bad = Sparsebeta1betaPlan119.bad2522 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan119.codes2522 Sparsebeta1betaPlan119.d2522
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan119.ok2522

theorem row1064 : (packedStencil 3 1064).NamedBank := by
  have cert := CompactRows.cover3_1064
  have equal : beta1betaModes.m1064.bad = Sparsebeta1betaPlan59.bad1064 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan59.codes1064 Sparsebeta1betaPlan59.d1064
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan59.ok1064

theorem row578 : (packedStencil 3 578).NamedBank := by
  have cert := CompactRows.cover3_578
  have equal : beta1betaModes.m578.bad = Sparsebeta1betaPlan37.bad578 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan37.codes578 Sparsebeta1betaPlan37.d578
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan37.ok578

theorem row2360 : (packedStencil 3 2360).NamedBank := by
  have cert := CompactRows.cover3_2360
  have equal : beta1betaModes.m2360.bad = Sparsebeta1betaPlan115.bad2360 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan115.codes2360 Sparsebeta1betaPlan115.d2360
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan115.ok2360

theorem row902 : (packedStencil 3 902).NamedBank := by
  have cert := CompactRows.cover3_902
  exact SparsePlan.bank_fixed cert 71 (by decide +kernel) (by decide +kernel)

theorem row416 : (packedStencil 3 416).NamedBank := by
  have cert := CompactRows.cover3_416
  have equal : beta1betaModes.m416.bad = Sparsebeta1betaPlan25.bad416 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan25.codes416 Sparsebeta1betaPlan25.d416
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan25.ok416

theorem row4412 : (packedStencil 3 4412).NamedBank := by
  have cert := CompactRows.cover3_4412
  exact SparsePlan.bank_fixed cert 227 (by decide +kernel) (by decide +kernel)

theorem row2954 : (packedStencil 3 2954).NamedBank := by
  have cert := CompactRows.cover3_2954
  have equal : beta1betaModes.m2954.bad = Sparsebeta1betaPlan158.bad2954 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsebeta1betaPlan158.codes2954 Sparsebeta1betaPlan158.d2954
    (by decide +kernel) (by decide +kernel) Sparsebeta1betaPlan158.ok2954

theorem row1496 : (packedStencil 3 1496).NamedBank := by
  have cert := CompactRows.cover3_1496
  exact SparsePlan.bank_fixed cert 45 (by decide +kernel) (by decide +kernel)

def codes : List ℕ := [4466,3008,1550,2522,1064,578,2360,902,416,4412,2954,1496]

theorem covered : ∀ w ∈ codes, (packedStencil 3 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row4466
  · exact row3008
  · exact row1550
  · exact row2522
  · exact row1064
  · exact row578
  · exact row2360
  · exact row902
  · exact row416
  · exact row4412
  · exact row2954
  · exact row1496

end Seven.GateCore.beta1betaCompactBank53
