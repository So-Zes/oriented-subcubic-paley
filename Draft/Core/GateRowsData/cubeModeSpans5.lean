module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.cubeBook8
public import Draft.Core.GateRowsData.cubeBook9

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.cubeModeSpans5

open GateSheet

def rows : List ModeRow := [
  cubeModes.m41616,
  cubeModes.m185958,
  cubeModes.m28494,
  cubeModes.m355086,
  cubeModes.m236988,
  cubeModes.m118890,
  cubeModes.m197622,
  cubeModes.m79524,
  cubeModes.m40158,
  cubeModes.m184500,
  cubeModes.m66402,
  cubeModes.m27036,
  cubeModes.m13914,
  cubeModes.m9540,
  cubeModes.m8082,
  cubeModes.m197136,
  cubeModes.m79038,
  cubeModes.m39672,
  cubeModes.m184014,
  cubeModes.m26550,
  cubeModes.m7596,
  cubeModes.m354438,
  cubeModes.m196974,
  cubeModes.m178020,
  cubeModes.m295506,
  cubeModes.m238644,
  cubeModes.m120546,
  cubeModes.m81180,
  cubeModes.m68058,
  cubeModes.m181782,
  cubeModes.m63684,
  cubeModes.m24318,
  cubeModes.m11196,
  cubeModes.m119088,
  cubeModes.m62226,
  cubeModes.m236700,
  cubeModes.m79236,
  cubeModes.m66114,
  cubeModes.m61740,
  cubeModes.m236538,
  cubeModes.m179676,
  cubeModes.m61578,
  cubeModes.m22212,
  cubeModes.m9090,
  cubeModes.m60120,
  cubeModes.m59634,
  cubeModes.m177570,
  cubeModes.m413388]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[7]!) = true := by decide +kernel

theorem spans : SpanList models[7]! rows :=
  ⟨cubeBook8.complete41616,
   cubeBook8.complete185958,
   cubeBook8.complete28494,
   cubeBook8.complete355086,
   cubeBook8.complete236988,
   cubeBook8.complete118890,
   cubeBook8.complete197622,
   cubeBook8.complete79524,
   cubeBook8.complete40158,
   cubeBook8.complete184500,
   cubeBook8.complete66402,
   cubeBook8.complete27036,
   cubeBook8.complete13914,
   cubeBook8.complete9540,
   cubeBook8.complete8082,
   cubeBook8.complete197136,
   cubeBook8.complete79038,
   cubeBook8.complete39672,
   cubeBook8.complete184014,
   cubeBook8.complete26550,
   cubeBook9.complete7596,
   cubeBook9.complete354438,
   cubeBook9.complete196974,
   cubeBook9.complete178020,
   cubeBook9.complete295506,
   cubeBook9.complete238644,
   cubeBook9.complete120546,
   cubeBook9.complete81180,
   cubeBook9.complete68058,
   cubeBook9.complete181782,
   cubeBook9.complete63684,
   cubeBook9.complete24318,
   cubeBook9.complete11196,
   cubeBook9.complete119088,
   cubeBook9.complete62226,
   cubeBook9.complete236700,
   cubeBook9.complete79236,
   cubeBook9.complete66114,
   cubeBook9.complete61740,
   cubeBook9.complete236538,
   cubeBook9.complete179676,
   cubeBook9.complete61578,
   cubeBook9.complete22212,
   cubeBook9.complete9090,
   cubeBook9.complete60120,
   cubeBook9.complete59634,
   cubeBook9.complete177570,
   cubeBook9.complete413388,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[7]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.cubeModeSpans5
