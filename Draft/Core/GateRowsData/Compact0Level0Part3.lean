module

public import Draft.Core.GateMirrorBank
public import Draft.Core.GateOrbitSupply
public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.K4Modes
public import Draft.Core.GateRowsData.TetraIrreducible1Book
public import Draft.Core.GateRowsData.TetraIrreducible1Expansion
public import Draft.Core.GateRowsData.TetraIrreducible2Book
public import Draft.Core.GateRowsData.TetraIrreducible2Expansion
public import Draft.Core.GateRowsData.TetraPrefixChecks
public import Draft.Core.GateSuppressedTable
public import Draft.Parts.Tables.GateG1_00
public import Draft.Parts.Tables.GateG1_02
public import Draft.Parts.Tables.GateG1_03

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover0_445 : Covers (packedStencil 0 445).kinds (packedStencil 0 445).rules K4Modes.m445.bad := by
  have tmp : Covers (packedStencil 0 445).kinds (packedStencil 0 445).rules Seven.GateG1.B25 :=
    cover_of_table (ks := (packedStencil 0 445).kinds) (rs := (packedStencil 0 445).rules)
      (ws := Seven.GateG1.W25) (bad := Seven.GateG1.B25) (packedStencil 0 445).tagged
      (RefereeRows.table (P:=(packedStencil 0 445)) (M:=Seven.GateG1.P25) (words:=Seven.GateG1.W25) (bad:=Seven.GateG1.B25)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T25)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_446 : Covers (packedStencil 0 446).kinds (packedStencil 0 446).rules K4Modes.m446.bad := by
  have tmp : Covers (packedStencil 0 446).kinds (packedStencil 0 446).rules TetraIrreducible1Expanded.m446.bad := by
    rw [←TetraIrreducible1Expansion.expand446]
    change Covers (packedStencil 0 446).kinds (packedStencil 0 446).rules (signedOrbit (packedStencil 0 446).kinds TetraIrreducible1Modes.m446.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible1Modes.m446) (pre:=[.run,.mark]) (ids:=TetraPrefixes.p21)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p21_complete
    · exact TetraIrreducible1Book.complete446
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 4 12 0x8765ba914320).toArray) (by decide +kernel) w hw

theorem cover0_447 : Covers (packedStencil 0 447).kinds (packedStencil 0 447).rules K4Modes.m447.bad := by
  have tmp : Covers (packedStencil 0 447).kinds (packedStencil 0 447).rules Seven.GateG1.B61 :=
    cover_of_table (ks := (packedStencil 0 447).kinds) (rs := (packedStencil 0 447).rules)
      (ws := Seven.GateG1.W61) (bad := Seven.GateG1.B61) (packedStencil 0 447).tagged
      (RefereeRows.table (P:=(packedStencil 0 447)) (M:=Seven.GateG1.P61) (words:=Seven.GateG1.W61) (bad:=Seven.GateG1.B61)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T61)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_448 : Covers (packedStencil 0 448).kinds (packedStencil 0 448).rules K4Modes.m448.bad := by
  have tmp : Covers (packedStencil 0 448).kinds (packedStencil 0 448).rules Seven.GateG1.B62 :=
    cover_of_table (ks := (packedStencil 0 448).kinds) (rs := (packedStencil 0 448).rules)
      (ws := Seven.GateG1.W62) (bad := Seven.GateG1.B62) (packedStencil 0 448).tagged
      (RefereeRows.table (P:=(packedStencil 0 448)) (M:=Seven.GateG1.P62) (words:=Seven.GateG1.W62) (bad:=Seven.GateG1.B62)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T62)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_451 : Covers (packedStencil 0 451).kinds (packedStencil 0 451).rules K4Modes.m451.bad := by
  have tmp : Covers (packedStencil 0 451).kinds (packedStencil 0 451).rules Seven.GateG1.B73 :=
    cover_of_table (ks := (packedStencil 0 451).kinds) (rs := (packedStencil 0 451).rules)
      (ws := Seven.GateG1.W73) (bad := Seven.GateG1.B73) (packedStencil 0 451).tagged
      (RefereeRows.table (P:=(packedStencil 0 451)) (M:=Seven.GateG1.P73) (words:=Seven.GateG1.W73) (bad:=Seven.GateG1.B73)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T73)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_453 : Covers (packedStencil 0 453).kinds (packedStencil 0 453).rules K4Modes.m453.bad := by
  have tmp : Covers (packedStencil 0 453).kinds (packedStencil 0 453).rules Seven.GateG1.B77 :=
    cover_of_table (ks := (packedStencil 0 453).kinds) (rs := (packedStencil 0 453).rules)
      (ws := Seven.GateG1.W77) (bad := Seven.GateG1.B77) (packedStencil 0 453).tagged
      (RefereeRows.table (P:=(packedStencil 0 453)) (M:=Seven.GateG1.P77) (words:=Seven.GateG1.W77) (bad:=Seven.GateG1.B77)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T77)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_454 : Covers (packedStencil 0 454).kinds (packedStencil 0 454).rules K4Modes.m454.bad := by
  have tmp : Covers (packedStencil 0 454).kinds (packedStencil 0 454).rules Seven.GateG1.B78 :=
    cover_of_table (ks := (packedStencil 0 454).kinds) (rs := (packedStencil 0 454).rules)
      (ws := Seven.GateG1.W78) (bad := Seven.GateG1.B78) (packedStencil 0 454).tagged
      (RefereeRows.table (P:=(packedStencil 0 454)) (M:=Seven.GateG1.P78) (words:=Seven.GateG1.W78) (bad:=Seven.GateG1.B78)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T78)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 4 12 0xba9876543210).toArray) (by decide +kernel) w hw

theorem cover0_500 : Covers (packedStencil 0 500).kinds (packedStencil 0 500).rules K4Modes.m500.bad := by
  have tmp : Covers (packedStencil 0 500).kinds (packedStencil 0 500).rules TetraIrreducible2Expanded.m500.bad := by
    rw [←TetraIrreducible2Expansion.expand500]
    change Covers (packedStencil 0 500).kinds (packedStencil 0 500).rules (signedOrbit (packedStencil 0 500).kinds TetraIrreducible2Modes.m500.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible2Modes.m500) (pre:=[]) (ids:=TetraPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p0_complete
    · exact TetraIrreducible2Book.complete500
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_527 : Covers (packedStencil 0 527).kinds (packedStencil 0 527).rules K4Modes.m527.bad := by
  have tmp : Covers (packedStencil 0 527).kinds (packedStencil 0 527).rules TetraIrreducible2Expanded.m527.bad := by
    rw [←TetraIrreducible2Expansion.expand527]
    change Covers (packedStencil 0 527).kinds (packedStencil 0 527).rules (signedOrbit (packedStencil 0 527).kinds TetraIrreducible2Modes.m527.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible2Modes.m527) (pre:=[]) (ids:=TetraPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p0_complete
    · exact TetraIrreducible2Book.complete527
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_529 : Covers (packedStencil 0 529).kinds (packedStencil 0 529).rules K4Modes.m529.bad := by
  have tmp : Covers (packedStencil 0 529).kinds (packedStencil 0 529).rules Seven.GateG1.B63 :=
    cover_of_table (ks := (packedStencil 0 529).kinds) (rs := (packedStencil 0 529).rules)
      (ws := Seven.GateG1.W63) (bad := Seven.GateG1.B63) (packedStencil 0 529).tagged
      (RefereeRows.table (P:=(packedStencil 0 529)) (M:=Seven.GateG1.P63) (words:=Seven.GateG1.W63) (bad:=Seven.GateG1.B63)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T63)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_535 : Covers (packedStencil 0 535).kinds (packedStencil 0 535).rules K4Modes.m535.bad := by
  have tmp : Covers (packedStencil 0 535).kinds (packedStencil 0 535).rules Seven.GateG1.B80 :=
    cover_of_table (ks := (packedStencil 0 535).kinds) (rs := (packedStencil 0 535).rules)
      (ws := Seven.GateG1.W80) (bad := Seven.GateG1.B80) (packedStencil 0 535).tagged
      (RefereeRows.table (P:=(packedStencil 0 535)) (M:=Seven.GateG1.P80) (words:=Seven.GateG1.W80) (bad:=Seven.GateG1.B80)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T80)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_553 : Covers (packedStencil 0 553).kinds (packedStencil 0 553).rules K4Modes.m553.bad := by
  have tmp : Covers (packedStencil 0 553).kinds (packedStencil 0 553).rules TetraIrreducible2Expanded.m553.bad := by
    rw [←TetraIrreducible2Expansion.expand553]
    change Covers (packedStencil 0 553).kinds (packedStencil 0 553).rules (signedOrbit (packedStencil 0 553).kinds TetraIrreducible2Modes.m553.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible2Modes.m553) (pre:=[]) (ids:=TetraPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p0_complete
    · exact TetraIrreducible2Book.complete553
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
