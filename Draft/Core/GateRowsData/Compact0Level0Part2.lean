module

public import Draft.Core.GateMirrorBank
public import Draft.Core.GateOrbitSupply
public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.K4Modes
public import Draft.Core.GateRowsData.TetraIrreducible1Book
public import Draft.Core.GateRowsData.TetraIrreducible1Expansion
public import Draft.Core.GateRowsData.TetraPrefixChecks
public import Draft.Core.GateSuppressedTable
public import Draft.Parts.Tables.GateG1_00
public import Draft.Parts.Tables.GateG1_01

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover0_373 : Covers (packedStencil 0 373).kinds (packedStencil 0 373).rules K4Modes.m373.bad := by
  have tmp : Covers (packedStencil 0 373).kinds (packedStencil 0 373).rules Seven.GateG1.B15 :=
    cover_of_table (ks := (packedStencil 0 373).kinds) (rs := (packedStencil 0 373).rules)
      (ws := Seven.GateG1.W15) (bad := Seven.GateG1.B15) (packedStencil 0 373).tagged
      (RefereeRows.table (P:=(packedStencil 0 373)) (M:=Seven.GateG1.P15) (words:=Seven.GateG1.W15) (bad:=Seven.GateG1.B15)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T15)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_374 : Covers (packedStencil 0 374).kinds (packedStencil 0 374).rules K4Modes.m374.bad := by
  have tmp : Covers (packedStencil 0 374).kinds (packedStencil 0 374).rules TetraIrreducible1Expanded.m374.bad := by
    rw [←TetraIrreducible1Expansion.expand374]
    change Covers (packedStencil 0 374).kinds (packedStencil 0 374).rules (signedOrbit (packedStencil 0 374).kinds TetraIrreducible1Modes.m374.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible1Modes.m374) (pre:=[.run,.mark]) (ids:=TetraPrefixes.p21)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p21_complete
    · exact TetraIrreducible1Book.complete374
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 5 24 0x7358b20ca28c1e7194815250629060).toArray) (by decide +kernel) w hw

theorem cover0_375 : Covers (packedStencil 0 375).kinds (packedStencil 0 375).rules K4Modes.m375.bad := by
  have tmp : Covers (packedStencil 0 375).kinds (packedStencil 0 375).rules Seven.GateG1.B48 :=
    cover_of_table (ks := (packedStencil 0 375).kinds) (rs := (packedStencil 0 375).rules)
      (ws := Seven.GateG1.W48) (bad := Seven.GateG1.B48) (packedStencil 0 375).tagged
      (RefereeRows.table (P:=(packedStencil 0 375)) (M:=Seven.GateG1.P48) (words:=Seven.GateG1.W48) (bad:=Seven.GateG1.B48)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T48)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_376 : Covers (packedStencil 0 376).kinds (packedStencil 0 376).rules K4Modes.m376.bad := by
  have tmp : Covers (packedStencil 0 376).kinds (packedStencil 0 376).rules Seven.GateG1.B49 :=
    cover_of_table (ks := (packedStencil 0 376).kinds) (rs := (packedStencil 0 376).rules)
      (ws := Seven.GateG1.W49) (bad := Seven.GateG1.B49) (packedStencil 0 376).tagged
      (RefereeRows.table (P:=(packedStencil 0 376)) (M:=Seven.GateG1.P49) (words:=Seven.GateG1.W49) (bad:=Seven.GateG1.B49)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T49)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 4 12 0xba9876543210).toArray) (by decide +kernel) w hw

theorem cover0_383 : Covers (packedStencil 0 383).kinds (packedStencil 0 383).rules K4Modes.m383.bad := by
  have tmp : Covers (packedStencil 0 383).kinds (packedStencil 0 383).rules TetraIrreducible1Expanded.m383.bad := by
    rw [←TetraIrreducible1Expansion.expand383]
    change Covers (packedStencil 0 383).kinds (packedStencil 0 383).rules (signedOrbit (packedStencil 0 383).kinds TetraIrreducible1Modes.m383.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible1Modes.m383) (pre:=[]) (ids:=TetraPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p0_complete
    · exact TetraIrreducible1Book.complete383
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_389 : Covers (packedStencil 0 389).kinds (packedStencil 0 389).rules K4Modes.m389.bad := by
  have tmp : Covers (packedStencil 0 389).kinds (packedStencil 0 389).rules TetraIrreducible1Expanded.m389.bad := by
    rw [←TetraIrreducible1Expansion.expand389]
    change Covers (packedStencil 0 389).kinds (packedStencil 0 389).rules (signedOrbit (packedStencil 0 389).kinds TetraIrreducible1Modes.m389.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible1Modes.m389) (pre:=[]) (ids:=TetraPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p0_complete
    · exact TetraIrreducible1Book.complete389
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_394 : Covers (packedStencil 0 394).kinds (packedStencil 0 394).rules K4Modes.m394.bad := by
  have tmp : Covers (packedStencil 0 394).kinds (packedStencil 0 394).rules TetraIrreducible1Expanded.m394.bad := by
    rw [←TetraIrreducible1Expansion.expand394]
    change Covers (packedStencil 0 394).kinds (packedStencil 0 394).rules (signedOrbit (packedStencil 0 394).kinds TetraIrreducible1Modes.m394.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible1Modes.m394) (pre:=[.mark,.run]) (ids:=TetraPrefixes.p12)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p12_complete
    · exact TetraIrreducible1Book.complete394
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 3 6 0x13948).toArray) (by decide +kernel) w hw

theorem cover0_400 : Covers (packedStencil 0 400).kinds (packedStencil 0 400).rules K4Modes.m400.bad := by
  have tmp : Covers (packedStencil 0 400).kinds (packedStencil 0 400).rules TetraIrreducible1Expanded.m400.bad := by
    rw [←TetraIrreducible1Expansion.expand400]
    change Covers (packedStencil 0 400).kinds (packedStencil 0 400).rules (signedOrbit (packedStencil 0 400).kinds TetraIrreducible1Modes.m400.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible1Modes.m400) (pre:=[.mark,.mark]) (ids:=TetraPrefixes.p11)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p11_complete
    · exact TetraIrreducible1Book.complete400
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_419 : Covers (packedStencil 0 419).kinds (packedStencil 0 419).rules K4Modes.m419.bad := by
  have tmp : Covers (packedStencil 0 419).kinds (packedStencil 0 419).rules TetraIrreducible1Expanded.m419.bad := by
    rw [←TetraIrreducible1Expansion.expand419]
    change Covers (packedStencil 0 419).kinds (packedStencil 0 419).rules (signedOrbit (packedStencil 0 419).kinds TetraIrreducible1Modes.m419.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible1Modes.m419) (pre:=[]) (ids:=TetraPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p0_complete
    · exact TetraIrreducible1Book.complete419
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_437 : Covers (packedStencil 0 437).kinds (packedStencil 0 437).rules K4Modes.m437.bad := by
  have tmp : Covers (packedStencil 0 437).kinds (packedStencil 0 437).rules Seven.GateG1.B39 :=
    cover_of_table (ks := (packedStencil 0 437).kinds) (rs := (packedStencil 0 437).rules)
      (ws := Seven.GateG1.W39) (bad := Seven.GateG1.B39) (packedStencil 0 437).tagged
      (RefereeRows.table (P:=(packedStencil 0 437)) (M:=Seven.GateG1.P39) (words:=Seven.GateG1.W39) (bad:=Seven.GateG1.B39)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T39)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_439 : Covers (packedStencil 0 439).kinds (packedStencil 0 439).rules K4Modes.m439.bad := by
  have tmp : Covers (packedStencil 0 439).kinds (packedStencil 0 439).rules Seven.GateG1.B55 :=
    cover_of_table (ks := (packedStencil 0 439).kinds) (rs := (packedStencil 0 439).rules)
      (ws := Seven.GateG1.W55) (bad := Seven.GateG1.B55) (packedStencil 0 439).tagged
      (RefereeRows.table (P:=(packedStencil 0 439)) (M:=Seven.GateG1.P55) (words:=Seven.GateG1.W55) (bad:=Seven.GateG1.B55)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T55)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_443 : Covers (packedStencil 0 443).kinds (packedStencil 0 443).rules K4Modes.m443.bad := by
  have tmp : Covers (packedStencil 0 443).kinds (packedStencil 0 443).rules Seven.GateG1.B40 :=
    cover_of_table (ks := (packedStencil 0 443).kinds) (rs := (packedStencil 0 443).rules)
      (ws := Seven.GateG1.W40) (bad := Seven.GateG1.B40) (packedStencil 0 443).tagged
      (RefereeRows.table (P:=(packedStencil 0 443)) (M:=Seven.GateG1.P40) (words:=Seven.GateG1.W40) (bad:=Seven.GateG1.B40)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T40)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
