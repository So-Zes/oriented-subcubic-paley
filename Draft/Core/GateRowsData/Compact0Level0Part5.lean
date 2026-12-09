module

public import Draft.Core.GateMirrorBank
public import Draft.Core.GateOrbitSupply
public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.K4Modes
public import Draft.Core.GateRowsData.TetraIrreducible3Book
public import Draft.Core.GateRowsData.TetraIrreducible3Expansion
public import Draft.Core.GateRowsData.TetraPrefixChecks
public import Draft.Core.GateSuppressedTable
public import Draft.Parts.Tables.GateG1_03

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover0_616 : Covers (packedStencil 0 616).kinds (packedStencil 0 616).rules K4Modes.m616.bad := by
  have tmp : Covers (packedStencil 0 616).kinds (packedStencil 0 616).rules TetraIrreducible3Expanded.m616.bad := by
    rw [←TetraIrreducible3Expansion.expand616]
    change Covers (packedStencil 0 616).kinds (packedStencil 0 616).rules (signedOrbit (packedStencil 0 616).kinds TetraIrreducible3Modes.m616.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible3Modes.m616) (pre:=[.mark,.mark]) (ids:=TetraPrefixes.p11)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p11_complete
    · exact TetraIrreducible3Book.complete616
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 5 18 0x22f839a162969408e629060).toArray) (by decide +kernel) w hw

theorem cover0_625 : Covers (packedStencil 0 625).kinds (packedStencil 0 625).rules K4Modes.m625.bad := by
  have tmp : Covers (packedStencil 0 625).kinds (packedStencil 0 625).rules TetraIrreducible3Expanded.m625.bad := by
    rw [←TetraIrreducible3Expansion.expand625]
    change Covers (packedStencil 0 625).kinds (packedStencil 0 625).rules (signedOrbit (packedStencil 0 625).kinds TetraIrreducible3Modes.m625.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible3Modes.m625) (pre:=[]) (ids:=TetraPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p0_complete
    · exact TetraIrreducible3Book.complete625
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_631 : Covers (packedStencil 0 631).kinds (packedStencil 0 631).rules K4Modes.m631.bad := by
  have tmp : Covers (packedStencil 0 631).kinds (packedStencil 0 631).rules TetraIrreducible3Expanded.m631.bad := by
    rw [←TetraIrreducible3Expansion.expand631]
    change Covers (packedStencil 0 631).kinds (packedStencil 0 631).rules (signedOrbit (packedStencil 0 631).kinds TetraIrreducible3Modes.m631.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible3Modes.m631) (pre:=[]) (ids:=TetraPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p0_complete
    · exact TetraIrreducible3Book.complete631
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_661 : Covers (packedStencil 0 661).kinds (packedStencil 0 661).rules K4Modes.m661.bad := by
  have tmp : Covers (packedStencil 0 661).kinds (packedStencil 0 661).rules TetraIrreducible3Expanded.m661.bad := by
    rw [←TetraIrreducible3Expansion.expand661]
    change Covers (packedStencil 0 661).kinds (packedStencil 0 661).rules (signedOrbit (packedStencil 0 661).kinds TetraIrreducible3Modes.m661.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible3Modes.m661) (pre:=[]) (ids:=TetraPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p0_complete
    · exact TetraIrreducible3Book.complete661
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_679 : Covers (packedStencil 0 679).kinds (packedStencil 0 679).rules K4Modes.m679.bad := by
  have tmp : Covers (packedStencil 0 679).kinds (packedStencil 0 679).rules Seven.GateG1.B86 :=
    cover_of_table (ks := (packedStencil 0 679).kinds) (rs := (packedStencil 0 679).rules)
      (ws := Seven.GateG1.W86) (bad := Seven.GateG1.B86) (packedStencil 0 679).tagged
      (RefereeRows.table (P:=(packedStencil 0 679)) (M:=Seven.GateG1.P86) (words:=Seven.GateG1.W86) (bad:=Seven.GateG1.B86)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T86)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_685 : Covers (packedStencil 0 685).kinds (packedStencil 0 685).rules K4Modes.m685.bad := by
  have tmp : Covers (packedStencil 0 685).kinds (packedStencil 0 685).rules Seven.GateG1.B87 :=
    cover_of_table (ks := (packedStencil 0 685).kinds) (rs := (packedStencil 0 685).rules)
      (ws := Seven.GateG1.W87) (bad := Seven.GateG1.B87) (packedStencil 0 685).tagged
      (RefereeRows.table (P:=(packedStencil 0 685)) (M:=Seven.GateG1.P87) (words:=Seven.GateG1.W87) (bad:=Seven.GateG1.B87)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T87)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_687 : Covers (packedStencil 0 687).kinds (packedStencil 0 687).rules K4Modes.m687.bad := by
  have tmp : Covers (packedStencil 0 687).kinds (packedStencil 0 687).rules TetraIrreducible3Expanded.m687.bad := by
    rw [←TetraIrreducible3Expansion.expand687]
    change Covers (packedStencil 0 687).kinds (packedStencil 0 687).rules (signedOrbit (packedStencil 0 687).kinds TetraIrreducible3Modes.m687.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible3Modes.m687) (pre:=[]) (ids:=TetraPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p0_complete
    · exact TetraIrreducible3Book.complete687
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_688 : Covers (packedStencil 0 688).kinds (packedStencil 0 688).rules K4Modes.m688.bad := by
  have tmp : Covers (packedStencil 0 688).kinds (packedStencil 0 688).rules TetraIrreducible3Expanded.m688.bad := by
    rw [←TetraIrreducible3Expansion.expand688]
    change Covers (packedStencil 0 688).kinds (packedStencil 0 688).rules (signedOrbit (packedStencil 0 688).kinds TetraIrreducible3Modes.m688.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible3Modes.m688) (pre:=[.mark,.mark]) (ids:=TetraPrefixes.p11)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p11_complete
    · exact TetraIrreducible3Book.complete688
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 4 12 0xba9187625430).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
