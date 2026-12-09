module

public import Draft.Core.GateMirrorBank
public import Draft.Core.GateOrbitSupply
public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.K4Modes
public import Draft.Core.GateRowsData.TetraIrreducible2Book
public import Draft.Core.GateRowsData.TetraIrreducible2Expansion
public import Draft.Core.GateRowsData.TetraIrreducible3Book
public import Draft.Core.GateRowsData.TetraIrreducible3Expansion
public import Draft.Core.GateRowsData.TetraPrefixChecks
public import Draft.Core.GateSuppressedTable
public import Draft.Parts.Tables.GateG1_00
public import Draft.Parts.Tables.GateG1_03

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover0_572 : Covers (packedStencil 0 572).kinds (packedStencil 0 572).rules K4Modes.m572.bad := by
  have tmp : Covers (packedStencil 0 572).kinds (packedStencil 0 572).rules TetraIrreducible2Expanded.m572.bad := by
    rw [←TetraIrreducible2Expansion.expand572]
    change Covers (packedStencil 0 572).kinds (packedStencil 0 572).rules (signedOrbit (packedStencil 0 572).kinds TetraIrreducible2Modes.m572.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible2Modes.m572) (pre:=[]) (ids:=TetraPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p0_complete
    · exact TetraIrreducible2Book.complete572
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_578 : Covers (packedStencil 0 578).kinds (packedStencil 0 578).rules K4Modes.m578.bad := by
  have tmp : Covers (packedStencil 0 578).kinds (packedStencil 0 578).rules TetraIrreducible2Expanded.m578.bad := by
    rw [←TetraIrreducible2Expansion.expand578]
    change Covers (packedStencil 0 578).kinds (packedStencil 0 578).rules (signedOrbit (packedStencil 0 578).kinds TetraIrreducible2Modes.m578.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible2Modes.m578) (pre:=[]) (ids:=TetraPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p0_complete
    · exact TetraIrreducible2Book.complete578
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_583 : Covers (packedStencil 0 583).kinds (packedStencil 0 583).rules K4Modes.m583.bad := by
  have tmp : Covers (packedStencil 0 583).kinds (packedStencil 0 583).rules TetraIrreducible2Expanded.m583.bad := by
    rw [←TetraIrreducible2Expansion.expand583]
    change Covers (packedStencil 0 583).kinds (packedStencil 0 583).rules (signedOrbit (packedStencil 0 583).kinds TetraIrreducible2Modes.m583.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible2Modes.m583) (pre:=[]) (ids:=TetraPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p0_complete
    · exact TetraIrreducible2Book.complete583
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_589 : Covers (packedStencil 0 589).kinds (packedStencil 0 589).rules K4Modes.m589.bad := by
  have tmp : Covers (packedStencil 0 589).kinds (packedStencil 0 589).rules TetraIrreducible2Expanded.m589.bad := by
    rw [←TetraIrreducible2Expansion.expand589]
    change Covers (packedStencil 0 589).kinds (packedStencil 0 589).rules (signedOrbit (packedStencil 0 589).kinds TetraIrreducible2Modes.m589.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible2Modes.m589) (pre:=[]) (ids:=TetraPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p0_complete
    · exact TetraIrreducible2Book.complete589
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_599 : Covers (packedStencil 0 599).kinds (packedStencil 0 599).rules K4Modes.m599.bad := by
  have tmp : Covers (packedStencil 0 599).kinds (packedStencil 0 599).rules TetraIrreducible2Expanded.m599.bad := by
    rw [←TetraIrreducible2Expansion.expand599]
    change Covers (packedStencil 0 599).kinds (packedStencil 0 599).rules (signedOrbit (packedStencil 0 599).kinds TetraIrreducible2Modes.m599.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible2Modes.m599) (pre:=[]) (ids:=TetraPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p0_complete
    · exact TetraIrreducible2Book.complete599
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_601 : Covers (packedStencil 0 601).kinds (packedStencil 0 601).rules K4Modes.m601.bad := by
  have tmp : Covers (packedStencil 0 601).kinds (packedStencil 0 601).rules Seven.GateG1.B65 :=
    cover_of_table (ks := (packedStencil 0 601).kinds) (rs := (packedStencil 0 601).rules)
      (ws := Seven.GateG1.W65) (bad := Seven.GateG1.B65) (packedStencil 0 601).tagged
      (RefereeRows.table (P:=(packedStencil 0 601)) (M:=Seven.GateG1.P65) (words:=Seven.GateG1.W65) (bad:=Seven.GateG1.B65)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T65)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_605 : Covers (packedStencil 0 605).kinds (packedStencil 0 605).rules K4Modes.m605.bad := by
  have tmp : Covers (packedStencil 0 605).kinds (packedStencil 0 605).rules TetraIrreducible2Expanded.m605.bad := by
    rw [←TetraIrreducible2Expansion.expand605]
    change Covers (packedStencil 0 605).kinds (packedStencil 0 605).rules (signedOrbit (packedStencil 0 605).kinds TetraIrreducible2Modes.m605.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible2Modes.m605) (pre:=[]) (ids:=TetraPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p0_complete
    · exact TetraIrreducible2Book.complete605
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_607 : Covers (packedStencil 0 607).kinds (packedStencil 0 607).rules K4Modes.m607.bad := by
  have tmp : Covers (packedStencil 0 607).kinds (packedStencil 0 607).rules Seven.GateG1.B30 :=
    cover_of_table (ks := (packedStencil 0 607).kinds) (rs := (packedStencil 0 607).rules)
      (ws := Seven.GateG1.W30) (bad := Seven.GateG1.B30) (packedStencil 0 607).tagged
      (RefereeRows.table (P:=(packedStencil 0 607)) (M:=Seven.GateG1.P30) (words:=Seven.GateG1.W30) (bad:=Seven.GateG1.B30)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T30)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 3 6 0x2c688).toArray) (by decide +kernel) w hw

theorem cover0_609 : Covers (packedStencil 0 609).kinds (packedStencil 0 609).rules K4Modes.m609.bad := by
  have tmp : Covers (packedStencil 0 609).kinds (packedStencil 0 609).rules TetraIrreducible2Expanded.m609.bad := by
    rw [←TetraIrreducible2Expansion.expand609]
    change Covers (packedStencil 0 609).kinds (packedStencil 0 609).rules (signedOrbit (packedStencil 0 609).kinds TetraIrreducible2Modes.m609.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible2Modes.m609) (pre:=[]) (ids:=TetraPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p0_complete
    · exact TetraIrreducible2Book.complete609
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_610 : Covers (packedStencil 0 610).kinds (packedStencil 0 610).rules K4Modes.m610.bad := by
  have tmp : Covers (packedStencil 0 610).kinds (packedStencil 0 610).rules TetraIrreducible3Expanded.m610.bad := by
    rw [←TetraIrreducible3Expansion.expand610]
    change Covers (packedStencil 0 610).kinds (packedStencil 0 610).rules (signedOrbit (packedStencil 0 610).kinds TetraIrreducible3Modes.m610.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible3Modes.m610) (pre:=[.mark,.run]) (ids:=TetraPrefixes.p12)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p12_complete
    · exact TetraIrreducible3Book.complete610
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 4 12 0x9876ba325410).toArray) (by decide +kernel) w hw

theorem cover0_613 : Covers (packedStencil 0 613).kinds (packedStencil 0 613).rules K4Modes.m613.bad := by
  have tmp : Covers (packedStencil 0 613).kinds (packedStencil 0 613).rules Seven.GateG1.B81 :=
    cover_of_table (ks := (packedStencil 0 613).kinds) (rs := (packedStencil 0 613).rules)
      (ws := Seven.GateG1.W81) (bad := Seven.GateG1.B81) (packedStencil 0 613).tagged
      (RefereeRows.table (P:=(packedStencil 0 613)) (M:=Seven.GateG1.P81) (words:=Seven.GateG1.W81) (bad:=Seven.GateG1.B81)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T81)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_615 : Covers (packedStencil 0 615).kinds (packedStencil 0 615).rules K4Modes.m615.bad := by
  have tmp : Covers (packedStencil 0 615).kinds (packedStencil 0 615).rules TetraIrreducible3Expanded.m615.bad := by
    rw [←TetraIrreducible3Expansion.expand615]
    change Covers (packedStencil 0 615).kinds (packedStencil 0 615).rules (signedOrbit (packedStencil 0 615).kinds TetraIrreducible3Modes.m615.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible3Modes.m615) (pre:=[]) (ids:=TetraPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p0_complete
    · exact TetraIrreducible3Book.complete615
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
