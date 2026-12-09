module

public import Draft.Core.GateMirrorBank
public import Draft.Core.GateOrbitSupply
public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.K4Modes
public import Draft.Core.GateRowsData.TetraIrreducible0Book
public import Draft.Core.GateRowsData.TetraIrreducible0Expansion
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

theorem cover0_125 : Covers (packedStencil 0 125).kinds (packedStencil 0 125).rules K4Modes.m125.bad := by
  have tmp : Covers (packedStencil 0 125).kinds (packedStencil 0 125).rules TetraIrreducible0Expanded.m125.bad := by
    rw [←TetraIrreducible0Expansion.expand125]
    change Covers (packedStencil 0 125).kinds (packedStencil 0 125).rules (signedOrbit (packedStencil 0 125).kinds TetraIrreducible0Modes.m125.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible0Modes.m125) (pre:=[]) (ids:=TetraPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p0_complete
    · exact TetraIrreducible0Book.complete125
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_131 : Covers (packedStencil 0 131).kinds (packedStencil 0 131).rules K4Modes.m131.bad := by
  have tmp : Covers (packedStencil 0 131).kinds (packedStencil 0 131).rules TetraIrreducible0Expanded.m131.bad := by
    rw [←TetraIrreducible0Expansion.expand131]
    change Covers (packedStencil 0 131).kinds (packedStencil 0 131).rules (signedOrbit (packedStencil 0 131).kinds TetraIrreducible0Modes.m131.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible0Modes.m131) (pre:=[]) (ids:=TetraPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p0_complete
    · exact TetraIrreducible0Book.complete131
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_133 : Covers (packedStencil 0 133).kinds (packedStencil 0 133).rules K4Modes.m133.bad := by
  have tmp : Covers (packedStencil 0 133).kinds (packedStencil 0 133).rules Seven.GateG1.B46 :=
    cover_of_table (ks := (packedStencil 0 133).kinds) (rs := (packedStencil 0 133).rules)
      (ws := Seven.GateG1.W46) (bad := Seven.GateG1.B46) (packedStencil 0 133).tagged
      (RefereeRows.table (P:=(packedStencil 0 133)) (M:=Seven.GateG1.P46) (words:=Seven.GateG1.W46) (bad:=Seven.GateG1.B46)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T46)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_150 : Covers (packedStencil 0 150).kinds (packedStencil 0 150).rules K4Modes.m150.bad := by
  have tmp : Covers (packedStencil 0 150).kinds (packedStencil 0 150).rules TetraIrreducible0Expanded.m150.bad := by
    rw [←TetraIrreducible0Expansion.expand150]
    change Covers (packedStencil 0 150).kinds (packedStencil 0 150).rules (signedOrbit (packedStencil 0 150).kinds TetraIrreducible0Modes.m150.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible0Modes.m150) (pre:=[]) (ids:=TetraPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p0_complete
    · exact TetraIrreducible0Book.complete150
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_151 : Covers (packedStencil 0 151).kinds (packedStencil 0 151).rules K4Modes.m151.bad := by
  have tmp : Covers (packedStencil 0 151).kinds (packedStencil 0 151).rules TetraIrreducible0Expanded.m151.bad := by
    rw [←TetraIrreducible0Expansion.expand151]
    change Covers (packedStencil 0 151).kinds (packedStencil 0 151).rules (signedOrbit (packedStencil 0 151).kinds TetraIrreducible0Modes.m151.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible0Modes.m151) (pre:=[]) (ids:=TetraPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p0_complete
    · exact TetraIrreducible0Book.complete151
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_156 : Covers (packedStencil 0 156).kinds (packedStencil 0 156).rules K4Modes.m156.bad := by
  have tmp : Covers (packedStencil 0 156).kinds (packedStencil 0 156).rules TetraIrreducible0Expanded.m156.bad := by
    rw [←TetraIrreducible0Expansion.expand156]
    change Covers (packedStencil 0 156).kinds (packedStencil 0 156).rules (signedOrbit (packedStencil 0 156).kinds TetraIrreducible0Modes.m156.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible0Modes.m156) (pre:=[]) (ids:=TetraPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p0_complete
    · exact TetraIrreducible0Book.complete156
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_157 : Covers (packedStencil 0 157).kinds (packedStencil 0 157).rules K4Modes.m157.bad := by
  have tmp : Covers (packedStencil 0 157).kinds (packedStencil 0 157).rules TetraIrreducible0Expanded.m157.bad := by
    rw [←TetraIrreducible0Expansion.expand157]
    change Covers (packedStencil 0 157).kinds (packedStencil 0 157).rules (signedOrbit (packedStencil 0 157).kinds TetraIrreducible0Modes.m157.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible0Modes.m157) (pre:=[]) (ids:=TetraPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p0_complete
    · exact TetraIrreducible0Book.complete157
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_203 : Covers (packedStencil 0 203).kinds (packedStencil 0 203).rules K4Modes.m203.bad := by
  have tmp : Covers (packedStencil 0 203).kinds (packedStencil 0 203).rules TetraIrreducible0Expanded.m203.bad := by
    rw [←TetraIrreducible0Expansion.expand203]
    change Covers (packedStencil 0 203).kinds (packedStencil 0 203).rules (signedOrbit (packedStencil 0 203).kinds TetraIrreducible0Modes.m203.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible0Modes.m203) (pre:=[]) (ids:=TetraPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p0_complete
    · exact TetraIrreducible0Book.complete203
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_205 : Covers (packedStencil 0 205).kinds (packedStencil 0 205).rules K4Modes.m205.bad := by
  have tmp : Covers (packedStencil 0 205).kinds (packedStencil 0 205).rules Seven.GateG1.B59 :=
    cover_of_table (ks := (packedStencil 0 205).kinds) (rs := (packedStencil 0 205).rules)
      (ws := Seven.GateG1.W59) (bad := Seven.GateG1.B59) (packedStencil 0 205).tagged
      (RefereeRows.table (P:=(packedStencil 0 205)) (M:=Seven.GateG1.P59) (words:=Seven.GateG1.W59) (bad:=Seven.GateG1.B59)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T59)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_211 : Covers (packedStencil 0 211).kinds (packedStencil 0 211).rules K4Modes.m211.bad := by
  have tmp : Covers (packedStencil 0 211).kinds (packedStencil 0 211).rules Seven.GateG1.B75 :=
    cover_of_table (ks := (packedStencil 0 211).kinds) (rs := (packedStencil 0 211).rules)
      (ws := Seven.GateG1.W75) (bad := Seven.GateG1.B75) (packedStencil 0 211).tagged
      (RefereeRows.table (P:=(packedStencil 0 211)) (M:=Seven.GateG1.P75) (words:=Seven.GateG1.W75) (bad:=Seven.GateG1.B75)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T75)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_228 : Covers (packedStencil 0 228).kinds (packedStencil 0 228).rules K4Modes.m228.bad := by
  have tmp : Covers (packedStencil 0 228).kinds (packedStencil 0 228).rules TetraIrreducible0Expanded.m228.bad := by
    rw [←TetraIrreducible0Expansion.expand228]
    change Covers (packedStencil 0 228).kinds (packedStencil 0 228).rules (signedOrbit (packedStencil 0 228).kinds TetraIrreducible0Modes.m228.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible0Modes.m228) (pre:=[]) (ids:=TetraPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p0_complete
    · exact TetraIrreducible0Book.complete228
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover0_229 : Covers (packedStencil 0 229).kinds (packedStencil 0 229).rules K4Modes.m229.bad := by
  have tmp : Covers (packedStencil 0 229).kinds (packedStencil 0 229).rules TetraIrreducible0Expanded.m229.bad := by
    rw [←TetraIrreducible0Expansion.expand229]
    change Covers (packedStencil 0 229).kinds (packedStencil 0 229).rules (signedOrbit (packedStencil 0 229).kinds TetraIrreducible0Modes.m229.bad)
    apply ModeRow.orbit_covers (m:=models[0]!) (row:=TetraIrreducible0Modes.m229) (pre:=[]) (ids:=TetraPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact TetraPrefixes.p0_complete
    · exact TetraIrreducible0Book.complete229
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
