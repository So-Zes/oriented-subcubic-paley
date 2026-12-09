module

public import Draft.Core.GateMirrorBank
public import Draft.Core.GateOrbitSupply
public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.K4Modes
public import Draft.Core.GateRowsData.TetraIrreducible0Book
public import Draft.Core.GateRowsData.TetraIrreducible0Expansion
public import Draft.Core.GateRowsData.TetraIrreducible1Book
public import Draft.Core.GateRowsData.TetraIrreducible1Expansion
public import Draft.Core.GateRowsData.TetraPrefixChecks
public import Draft.Core.GateSuppressedTable
public import Draft.Parts.Tables.GateG1_00

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover0_287 : Covers (packedStencil 0 287).kinds (packedStencil 0 287).rules K4Modes.m287.bad := by
  have tmp : Covers (packedStencil 0 287).kinds (packedStencil 0 287).rules Seven.GateG1.B31 :=
    cover_of_table (ks := (packedStencil 0 287).kinds) (rs := (packedStencil 0 287).rules)
      (ws := Seven.GateG1.W31) (bad := Seven.GateG1.B31) (packedStencil 0 287).tagged
      (RefereeRows.table (P:=(packedStencil 0 287)) (M:=Seven.GateG1.P31) (words:=Seven.GateG1.W31) (bad:=Seven.GateG1.B31)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T31)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_293 : Covers (packedStencil 0 293).kinds (packedStencil 0 293).rules K4Modes.m293.bad := by
  have tmp : Covers (packedStencil 0 293).kinds (packedStencil 0 293).rules Seven.GateG1.B35 :=
    cover_of_table (ks := (packedStencil 0 293).kinds) (rs := (packedStencil 0 293).rules)
      (ws := Seven.GateG1.W35) (bad := Seven.GateG1.B35) (packedStencil 0 293).tagged
      (RefereeRows.table (P:=(packedStencil 0 293)) (M:=Seven.GateG1.P35) (words:=Seven.GateG1.W35) (bad:=Seven.GateG1.B35)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T35)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_295 : Covers (packedStencil 0 295).kinds (packedStencil 0 295).rules K4Modes.m295.bad := by
  have tmp : Covers (packedStencil 0 295).kinds (packedStencil 0 295).rules Seven.GateG1.B44 :=
    cover_of_table (ks := (packedStencil 0 295).kinds) (rs := (packedStencil 0 295).rules)
      (ws := Seven.GateG1.W44) (bad := Seven.GateG1.B44) (packedStencil 0 295).tagged
      (RefereeRows.table (P:=(packedStencil 0 295)) (M:=Seven.GateG1.P44) (words:=Seven.GateG1.W44) (bad:=Seven.GateG1.B44)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T44)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_311 : Covers (packedStencil 0 311).kinds (packedStencil 0 311).rules K4Modes.m311.bad := by
  have tmp : Covers (packedStencil 0 311).kinds (packedStencil 0 311).rules TetraIrreducible0Expanded.m311.bad := by
    rw [←TetraIrreducible0Expansion.expand311]
    change Covers (packedStencil 0 311).kinds (packedStencil 0 311).rules (signedOrbit (packedStencil 0 311).kinds TetraIrreducible0Modes.m311.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible0Modes.m311) (pre:=[]) (ids:=TetraPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p0_complete
    · exact TetraIrreducible0Book.complete311
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_341 : Covers (packedStencil 0 341).kinds (packedStencil 0 341).rules K4Modes.m341.bad := by
  have tmp : Covers (packedStencil 0 341).kinds (packedStencil 0 341).rules TetraIrreducible1Expanded.m341.bad := by
    rw [←TetraIrreducible1Expansion.expand341]
    change Covers (packedStencil 0 341).kinds (packedStencil 0 341).rules (signedOrbit (packedStencil 0 341).kinds TetraIrreducible1Modes.m341.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible1Modes.m341) (pre:=[]) (ids:=TetraPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p0_complete
    · exact TetraIrreducible1Book.complete341
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_347 : Covers (packedStencil 0 347).kinds (packedStencil 0 347).rules K4Modes.m347.bad := by
  have tmp : Covers (packedStencil 0 347).kinds (packedStencil 0 347).rules TetraIrreducible1Expanded.m347.bad := by
    rw [←TetraIrreducible1Expansion.expand347]
    change Covers (packedStencil 0 347).kinds (packedStencil 0 347).rules (signedOrbit (packedStencil 0 347).kinds TetraIrreducible1Modes.m347.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible1Modes.m347) (pre:=[]) (ids:=TetraPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p0_complete
    · exact TetraIrreducible1Book.complete347
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_359 : Covers (packedStencil 0 359).kinds (packedStencil 0 359).rules K4Modes.m359.bad := by
  have tmp : Covers (packedStencil 0 359).kinds (packedStencil 0 359).rules Seven.GateG1.B33 :=
    cover_of_table (ks := (packedStencil 0 359).kinds) (rs := (packedStencil 0 359).rules)
      (ws := Seven.GateG1.W33) (bad := Seven.GateG1.B33) (packedStencil 0 359).tagged
      (RefereeRows.table (P:=(packedStencil 0 359)) (M:=Seven.GateG1.P33) (words:=Seven.GateG1.W33) (bad:=Seven.GateG1.B33)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T33)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_364 : Covers (packedStencil 0 364).kinds (packedStencil 0 364).rules K4Modes.m364.bad := by
  have tmp : Covers (packedStencil 0 364).kinds (packedStencil 0 364).rules Seven.GateG1.B0 :=
    cover_of_table (ks := (packedStencil 0 364).kinds) (rs := (packedStencil 0 364).rules)
      (ws := Seven.GateG1.W0) (bad := Seven.GateG1.B0) (packedStencil 0 364).tagged
      (RefereeRows.table (P:=(packedStencil 0 364)) (M:=Seven.GateG1.P0) (words:=Seven.GateG1.W0) (bad:=Seven.GateG1.B0)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T0)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_365 : Covers (packedStencil 0 365).kinds (packedStencil 0 365).rules K4Modes.m365.bad := by
  have tmp : Covers (packedStencil 0 365).kinds (packedStencil 0 365).rules Seven.GateG1.B5 :=
    cover_of_table (ks := (packedStencil 0 365).kinds) (rs := (packedStencil 0 365).rules)
      (ws := Seven.GateG1.W5) (bad := Seven.GateG1.B5) (packedStencil 0 365).tagged
      (RefereeRows.table (P:=(packedStencil 0 365)) (M:=Seven.GateG1.P5) (words:=Seven.GateG1.W5) (bad:=Seven.GateG1.B5)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T5)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 3 6 0x2c688).toArray) (by decide +kernel) w hw

theorem cover0_367 : Covers (packedStencil 0 367).kinds (packedStencil 0 367).rules K4Modes.m367.bad := by
  have tmp : Covers (packedStencil 0 367).kinds (packedStencil 0 367).rules Seven.GateG1.B10 :=
    cover_of_table (ks := (packedStencil 0 367).kinds) (rs := (packedStencil 0 367).rules)
      (ws := Seven.GateG1.W10) (bad := Seven.GateG1.B10) (packedStencil 0 367).tagged
      (RefereeRows.table (P:=(packedStencil 0 367)) (M:=Seven.GateG1.P10) (words:=Seven.GateG1.W10) (bad:=Seven.GateG1.B10)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T10)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_368 : Covers (packedStencil 0 368).kinds (packedStencil 0 368).rules K4Modes.m368.bad := by
  have tmp : Covers (packedStencil 0 368).kinds (packedStencil 0 368).rules TetraIrreducible1Expanded.m368.bad := by
    rw [←TetraIrreducible1Expansion.expand368]
    change Covers (packedStencil 0 368).kinds (packedStencil 0 368).rules (signedOrbit (packedStencil 0 368).kinds TetraIrreducible1Modes.m368.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible1Modes.m368) (pre:=[.run,.run]) (ids:=TetraPrefixes.p22)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p22_complete
    · exact TetraIrreducible1Book.complete368
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 4 12 0x8976ab235410).toArray) (by decide +kernel) w hw

theorem cover0_371 : Covers (packedStencil 0 371).kinds (packedStencil 0 371).rules K4Modes.m371.bad := by
  have tmp : Covers (packedStencil 0 371).kinds (packedStencil 0 371).rules Seven.GateG1.B36 :=
    cover_of_table (ks := (packedStencil 0 371).kinds) (rs := (packedStencil 0 371).rules)
      (ws := Seven.GateG1.W36) (bad := Seven.GateG1.B36) (packedStencil 0 371).tagged
      (RefereeRows.table (P:=(packedStencil 0 371)) (M:=Seven.GateG1.P36) (words:=Seven.GateG1.W36) (bad:=Seven.GateG1.B36)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T36)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
